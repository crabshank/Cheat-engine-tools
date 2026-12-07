-- Disassembler mnemonics - crabshank (Lua 5.1 Compatible)
local procID = getOpenedProcessID()

local string = string
local string_match = string.match
local string_format = string.format
local math_floor = math.floor

local function splitDisassembledString_fixDblMinus(d)
    local extraField, instruction, bytes, address = splitDisassembledString(d)
    if instruction and instruction:find("--", 1, true) then
        instruction =
            instruction:gsub(
            "%b[]",
            function(b)
                return (b:gsub("%-%-+(%x+)", "-%1"))
            end
        )
    end
    return extraField, instruction, bytes, address
end

local function trim_str(s)
    if not s then
        return nil
    end
    return string_match(s, "^()%s*$") and "" or string_match(s, "^%s*(.*%S)")
end

local function string_match_t(s, p)
    if not s then
        return nil
    end
    return trim_str(string_match(s, p))
end

local visDis = getVisibleDisassembler()
local allDisassemblerNotes = {}

local function parseShuffle3Op(instruction)
	-- 1. Standard comma-separated format: "pshufd xmm4, xmm4, 00"
	local dst_op = string_match_t(instruction, '%s+([^,]+),.+')
	local src1   = string_match_t(instruction, '%s+[^,]+,([^,]+),.+')
	local imm8   = string_match_t(instruction, '%s+[^,]+,[^,]+,(.+)')

	-- 2. CE missing-comma quirk: last operand is always 2 hex digits optionally preceded by '-'
	-- Handles "xmm400", "xmm1500", "xmm4-01", "[r8]55", "[r8+10]-01"
	if not src1 or not imm8 then
		local raw_rest = string_match_t(instruction, '%s+[^,]+,(.+)')
		if raw_rest then
			local s_part, i_part = string_match(raw_rest, '^(.-)%s*(%-?[0-9a-fA-F][0-9a-fA-F])$')
			if s_part and i_part and s_part ~= '' then
				src1 = trim_str(s_part)
				imm8 = i_part
			end
		end
	end

	return dst_op, src1, imm8
end

local function get_nth(n)
    local ns = tostring(n)
    local lns = #ns
    local z = ns:sub(lns, lns)
    local z2 = ns:sub(lns - 1, lns)
    local a = ns:sub(1, lns - 1)
    if lns == 1 then
        a = ""
        z2 = ""
    end
    if z == "1" and z2 ~= "11" then
        return a .. z .. "st"
    elseif z == "2" and z2 ~= "12" then
        return a .. z .. "nd"
    elseif z == "3" and z2 ~= "13" then
        return a .. z .. "rd"
    else
        return a .. z .. "th"
    end
end

local function getOnes(bin)
    local r = {}
    local rc = 1
    for i = 1, #bin do
        local bi = bin[i]
        if bi == 1 then
            if r[rc] == nil then
                r[rc] = {i, i}
            else
                r[rc][2] = i
            end
        elseif #r > 0 and r[rc] ~= nil then
            rc = rc + 1
        end
    end

    local st = {}
    for i = 1, #r do
        local ri = r[i]
        if ri[1] == ri[2] then
            table.insert(st, get_nth(ri[1]))
        else
            table.insert(st, get_nth(ri[1]) .. "-" .. get_nth(ri[2]))
        end
    end
    return {r, st}
end

local function bitUnit(st)
    if #st > 1 then return "bits" end
    if #st == 1 and type(st[1]) == "string" and st[1]:find("-", 1, true) then
        return "bits"
    end
    return "bit"
end

local function getOperandBits(op)
    if not op then
        return nil
    end
    local clean = op:lower():gsub("%s+", "")

    -- 1. Vector & scalar memory operands
    if clean:find("zmmword") then
        return 512
    end
    if clean:find("ymmword") then
        return 256
    end
    if clean:find("xmmword") or clean:find("oword") or clean:find("dqword") then
        return 128
    end
    if clean:find("byteptr") or clean:find("byte%[") then
        return 8
    end
    if clean:find("wordptr") or clean:find("word%[") then
        if clean:find("qword") then
            return 64
        end
        if clean:find("dword") then
            return 32
        end
        return 16
    end

    -- 2. Vector registers (xmm0-31, ymm0-31, zmm0-31)
    if clean:match("^zmm%d+$") then
        return 512
    end
    if clean:match("^ymm%d+$") then
        return 256
    end
    if clean:match("^xmm%d+$") then
        return 128
    end

    -- 3. General-purpose registers
    if clean:match("^r[abcd]x$") or clean:match("^r[sd]i$") or clean:match("^r[bs]p$") or clean:match("^r%d+$") then
        return 64
    elseif clean:match("^e[abcd]x$") or clean:match("^e[sd]i$") or clean:match("^e[bs]p$") or clean:match("^r%d+d$") then
        return 32
    elseif clean:match("^[abcd]x$") or clean:match("^[sd]i$") or clean:match("^[bs]p$") or clean:match("^r%d+w$") then
        return 16
    elseif clean:match("^[abcd][lh]$") or clean:match("^[sd]il$") or clean:match("^[bs]pl$") or clean:match("^r%d+b$") then
        return 8
    end

    return nil
end

local function toUnsigned(imm, bits)
    if bits then
        if bits > 52 then
            bits = 52
        end -- Keep within Lua 5.1 53-bit float integer precision
        local mod = 2 ^ bits
        return ((imm % mod) + mod) % mod
    end
    if imm >= 0 then
        return imm
    end

    local b = 1
    while imm < -(2 ^ (b * 8 - 1)) do
        b = b + 1
    end
    return imm + (2 ^ (b * 8))
end

local function binToInt(bin)
	local val = 0
	local pow = 1
	for i = 1, #bin do
		if bin[i] == 1 then
			val = val + pow
		end
		pow = pow * 2
	end
	return val
end

local getBits = function(num, asTable, paddTable)
    local x = {}
    if num < 0 then
        num = toUnsigned(num)
    end
    if num == 0 then
        if asTable == true then
            x = {0}
            if paddTable ~= nil then
                for i = #x + 1, paddTable do
                    x[i] = 0
                end
            end
            return x
        else
            return "0"
        end
    end
    while num > 0 do
        local rest = math_floor(num % 2)
        table.insert(x, rest)
        num = math_floor((num - rest) / 2)
    end
    if asTable == true then
        if paddTable ~= nil then
            for i = #x + 1, paddTable do
                x[i] = 0
            end
        end
        return x
    else
        return table.concat(x)
    end
end

-- Exact 64-bit sign-extension bit builder (avoids 53-bit double precision loss)
local function getBits64Signed(imm)
    if imm >= 0 then
        return getBits(imm, true, 64)
    end
    local pos_bits = getBits(-imm - 1, true, 64)
    local inv = {}
    for i = 1, 64 do
        inv[i] = (pos_bits[i] == 1) and 0 or 1
    end
    return inv
end

local shfs = {}

shfs["rol"] = function(op, nimm)
    if nimm == true then
        return string.format("Rotate bits (position: n -> n+%s)", op)
    end
    return string.format("Rotate bits (position: n -> n+%d)", op)
end

shfs["ror"] = function(op, nimm)
    if nimm == true then
        return string.format("Rotate bits (position: n -> n-%s)", op)
    end
    return string.format("Rotate bits (position: n -> n-%d)", op)
end

shfs["shl"] = function(op, nimm)
    if nimm == true then
        return string.format("Shift bits (position: n -> n+%s)", op)
    end
    return string.format("Shift bits (position: n -> n+%d)", op)
end
shfs["sal"] = shfs["shl"]

shfs["shr"] = function(op, nimm)
    if nimm == true then
        return string.format("Shift bits (position: n -> n-%s)", op)
    end
    return string.format("Shift bits (position: n -> n-%d)", op)
end

shfs["sar"] = function(op, nimm)
    if nimm == true then
        return string.format("Shift bits, but preserve sign bit (position: n -> n-%s)", op)
    end
    return string.format("Shift bits, but preserve sign bit (position: n -> n-%d)", op)
end

local ops = {}

ops["and"] = function(imm, bin, op1, op2)
    if imm == true then
        local r = getOnes(bin)
        local st = r[2]
        local stl = #st
        if stl == 0 then
            return "Clear all bits"
        else
			local by = bitUnit(st)
			local s
			if stl == 1 then
				s = st[1]
			elseif stl == 2 then
				s = st[1] .. " and " .. st[2]
			else
				local copy = {}
				for i = 1, stl do copy[i] = st[i] end
				copy[stl] = "and " .. copy[stl]
				s = table.concat(copy, ", ")
			end
            return "Clear all bits except: " .. s
        end
    else
        return "If the nth bit of " .. op2 .. "~=1, then clear the nth bit of " .. op1
    end
end

ops["test"] = function(imm, bin, op1, op2)
    if imm == true then
        local r = getOnes(bin)
        local st = r[2]
        local stl = #st
        if stl == 0 then
            return ""
        else
			local by = bitUnit(st)
			local s
			if stl == 1 then
				s = st[1]
			elseif stl == 2 then
				s = st[1] .. " and " .. st[2]
			else
				local copy = {}
				for i = 1, stl do copy[i] = st[i] end
				copy[stl] = "and " .. copy[stl]
				s = table.concat(copy, ", ")
			end
            return s .. " " .. by .. "==0?"
        end
    elseif op1 == op2 then
        return op1 .. "==0? " .. op1 .. "<0? Parity?"
    else
        return 'Get the positions of the "1" bits in ' ..
            op2 .. ", do all the bits in those positions of " .. op1 .. "==0?"
    end
end

ops["xor"] = function(imm, bin, op1, op2)
    if imm == true then
        local r = getOnes(bin)
        local st = r[2]
        local stl = #st
        if stl == 0 then
            return ""
        else
            local by = bitUnit(st)
			local s
			if stl == 1 then
				s = st[1]
			elseif stl == 2 then
				s = st[1] .. " and " .. st[2]
			else
				local copy = {}
				for i = 1, stl do copy[i] = st[i] end
				copy[stl] = "and " .. copy[stl]
				s = table.concat(copy, ", ")
			end
            return "Invert: " .. s .. " " .. by
        end
    elseif op1 == op2 then
        return "Clear " .. op1
    else
        return "If the nth bit of " .. op2 .. "==1, then invert the nth bit of " .. op1
    end
end

ops['bt'] = function(imm, bin, op1, op2)
	if imm == true then
		local bit_pos = binToInt(bin)
		return 'Copy ' .. get_nth(bit_pos + 1) .. ' bit of ' .. op1 .. ' to CF'
	else
		return 'Copy bit [0,…] ' .. op2 .. ' of ' .. op1 .. ' to CF'
	end
end

ops['bts'] = function(imm, bin, op1, op2)
	if imm == true then
		local bit_pos = binToInt(bin)
		local nth = get_nth(bit_pos + 1)
		return 'Copy ' .. nth .. ' bit of ' .. op1 .. ' to CF, then set ' .. nth .. ' bit to 1'
	else
		return 'Copy bit [0,…] ' .. op2 .. ' of ' .. op1 .. ' to CF, then set bit [' .. op2 .. '] to 1'
	end
end

ops['btr'] = function(imm, bin, op1, op2)
	if imm == true then
		local bit_pos = binToInt(bin)
		local nth = get_nth(bit_pos + 1)
		return 'Copy ' .. nth .. ' bit of ' .. op1 .. ' to CF, then clear ' .. nth .. ' bit'
	else
		return 'Copy bit [0,…] ' .. op2 .. ' of ' .. op1 .. ' to CF, then clear bit [' .. op2 .. ']'
	end
end

ops['btc'] = function(imm, bin, op1, op2)
	if imm == true then
		local bit_pos = binToInt(bin)
		local nth = get_nth(bit_pos + 1)
		return 'Copy ' .. nth .. ' bit of ' .. op1 .. ' to CF, then invert ' .. nth .. ' bit'
	else
		return 'Copy bit [0,…] ' .. op2 .. ' of ' .. op1 .. ' to CF, then invert bit [' .. op2 .. ']'
	end
end


ops["bsf"] = function(imm, bin, op1, op2)
    return 'Store index [0,…] of lowest "1" bit in ' .. op2 .. " into " .. op1 .. " (ZF=1 if " .. op2 .. "==0)"
end

ops["bsr"] = function(imm, bin, op1, op2)
    return 'Store index [0,…] of highest "1" bit in ' .. op2 .. " into " .. op1 .. " (ZF=1 if " .. op2 .. "==0)"
end

ops["popcnt"] = function(imm, bin, op1, op2)
    return 'Count "1" bits in ' .. op2 .. " and store in " .. op1
end

ops["or"] = function(imm, bin, op1, op2)
    if imm == true then
        local r = getOnes(bin)
        local st = r[2]
        local stl = #st
        if stl == 0 then
            return ""
        else
            local by = bitUnit(st)
            local s
			if stl == 1 then
				s = st[1]
			elseif stl == 2 then
				s = st[1] .. " and " .. st[2]
			else
				local copy = {}
				for i = 1, stl do copy[i] = st[i] end
				copy[stl] = "and " .. copy[stl]
				s = table.concat(copy, ", ")
			end
            return "Set: " .. s .. " " .. by .. " to 1"
        end
    else
        return "If the nth bit of " .. op2 .. "==1, then set the nth bit of " .. op1 .. " to 1"
    end
end

-- Legacy SSE vector bitwise aliases
ops["pand"] = ops["and"]
ops["por"] = ops["or"]
ops["pxor"] = ops["xor"]
ops["ptest"] = ops["test"]

-- VEX 3-operand bitwise wrappers (dst = src1 OP src2)
ops["vpand"] = function(imm, bin, dst, src1, src2)
    return string_format("%s := (%s) & (%s) [%s]", dst, src1, src2, ops["and"](false, nil, src1, src2))
end

ops["vpor"] = function(imm, bin, dst, src1, src2)
    return string_format("%s := (%s) | (%s) [%s]", dst, src1, src2, ops["or"](false, nil, src1, src2))
end

ops["vpxor"] = function(imm, bin, dst, src1, src2)
    if src1 == src2 then
        return "Clear " .. dst
    end
    return string_format("%s := (%s) ^ (%s) [%s]", dst, src1, src2, ops["xor"](false, nil, src1, src2))
end

ops["vptest"] = function(imm, bin, dst, src1, src2)
    return string_format("ZF=1 if (%s & %s)==0 | CF=1 if (~%s & %s)==0", dst, src1, dst, src1)
end

-- Bitwise AND-NOT: dst = (~dst) & src (clears bits in dst where src has 1s)
ops["andn"] = function(imm, bin, op1, op2)
	return "If the nth bit of " .. op2 .. "==1, then clear the nth bit of " .. op1
end

-- Legacy SSE floating-point & integer bitwise aliases
ops["andps"]  = ops["and"]
ops["andpd"]  = ops["and"]
ops["orps"]   = ops["or"]
ops["orpd"]   = ops["or"]
ops["xorps"]  = ops["xor"]
ops["xorpd"]  = ops["xor"]
ops["andnps"] = ops["andn"]
ops["andnpd"] = ops["andn"]
ops["pandn"]  = ops["andn"]

-- VEX 3-operand floating-point & integer bitwise wrappers (dst = src1 OP src2)
ops["vandps"]  = ops["vpand"]
ops["vandpd"]  = ops["vpand"]
ops["vorps"]   = ops["vpor"]
ops["vorpd"]   = ops["vpor"]
ops["vxorps"]  = ops["vpxor"]
ops["vxorpd"]  = ops["vpxor"]

ops["vandnps"] = function(imm, bin, dst, src1, src2)
	return string_format("%s := (~%s) & (%s) [%s]", dst, src1, src2, ops["andn"](false, nil, src1, src2))
end
ops["vandnpd"] = ops["vandnps"]
ops["vpandn"]  = ops["vandnps"]


local function checkFloatSignMask(opcd, dst_op, src1, mem_op)
	if not mem_op then return nil end
	local hex_addr = string_match(mem_op, '%[%s*([0-9a-fA-F]+)%s*%]')
	if not hex_addr then return nil end

	local mem_addr = tonumber(hex_addr, 16)
	if not mem_addr then return nil end

	local is_ymm = (getOperandBits(dst_op) == 256)
	local byte_count = is_ymm and 32 or 16
	local tbl = readBytes(mem_addr, byte_count, true)
	if not tbl or #tbl ~= byte_count then return nil end

	-- Normalize opcode (strip leading 'v' for VEX)
	local base_op = opcd:gsub('^v', '')
	local is_double = (base_op:sub(-2) == 'pd')
	local step = is_double and 8 or 4
	local lane_count = byte_count / step
	local type_name = is_double and 'double' or 'float'

	local lane_tags = {}
	local has_sign_op = false

	for lane = 0, lane_count - 1 do
		local off = lane * step
		-- Check little-endian bytes for 0x8000... (sign bit) or 0x7FFF... (abs mask) or 0x0000... or 0xFFFF...
		local all_zero = true
		local all_ff = true
		local low_zero = true
		for b = 1, step - 1 do
			if tbl[off + b] ~= 0x00 then all_zero = false; low_zero = false end
			if tbl[off + b] ~= 0xFF then all_ff = false end
		end
		local msb = tbl[off + step]
		if msb ~= 0x00 then all_zero = false end
		if msb ~= 0xFF then all_ff = false end

		local is_sign_bit = (low_zero and msb == 0x80)
		local is_abs_mask = (all_ff == false and msb == 0x7F)
		if is_abs_mask then
			for b = 1, step - 1 do
				if tbl[off + b] ~= 0xFF then is_abs_mask = false break end
			end
		end

		local tag = nil
		if base_op == 'xorps' or base_op == 'xorpd' or base_op == 'pxor' then
			if is_sign_bit then tag = 'Negate'; has_sign_op = true
			elseif all_zero then tag = 'Keep'
			elseif all_ff then tag = 'Invert'
			end
		elseif base_op == 'andps' or base_op == 'andpd' or base_op == 'pand' then
			if is_abs_mask then tag = 'Abs'; has_sign_op = true
			elseif is_sign_bit then tag = 'SignBit'; has_sign_op = true
			elseif all_ff then tag = 'Keep'
			elseif all_zero then tag = 'Zero'
			end
		elseif base_op == 'andnps' or base_op == 'andnpd' or base_op == 'pandn' then
			-- dst = (~dst) & mem  (or ~src1 & mem in VEX)
			if is_abs_mask then tag = 'Abs(~' .. src1 .. ')'; has_sign_op = true
			elseif is_sign_bit then tag = 'SignBit(~' .. src1 .. ')'; has_sign_op = true
			elseif all_zero then tag = 'Zero'
			end
		end

		if not tag then
			return nil -- Not a recognized sign/zero/all-ones mask pattern
		end
		lane_tags[lane + 1] = tag
	end

	if not has_sign_op then return nil end

	-- Summarize cleanly if all lanes do the same thing (e.g., all 4 floats negated)
	local first = lane_tags[1]
	local all_same = true
	for i = 2, lane_count do
		if lane_tags[i] ~= first then all_same = false break end
	end

	if all_same then
		if first == 'Negate' then
			return string_format('%s := Negate all %ss in %s', dst_op, type_name, src1)
		elseif first == 'Abs' then
			return string_format('%s := Abs(all %ss in %s)', dst_op, type_name, src1)
		elseif first == 'SignBit' then
			return string_format('%s := Sign bit(s) of %s', dst_op, src1)
		end
	end

	-- Per-lane summary (great for scalar float[0] tricks like [0x80000000, 0, 0, 0])
	local parts = {}
	for i = 1, lane_count do
		local t = lane_tags[i]
		local idx = i - 1
		if t == 'Negate' then
			table.insert(parts, string_format('%s[%d]:=-%s[%d]', dst_op, idx, src1, idx))
		elseif t == 'Abs' then
			table.insert(parts, string_format('%s[%d]:=Abs(%s[%d])', dst_op, idx, src1, idx))
		elseif t == 'SignBit' then
			table.insert(parts, string_format('%s[%d]:=Sign(%s[%d])', dst_op, idx, src1, idx))
		elseif t == 'Zero' then
			table.insert(parts, string_format('%s[%d]:=0', dst_op, idx))
		elseif t == 'Keep' and dst_op ~= src1 then
			table.insert(parts, string_format('%s[%d]:=%s[%d]', dst_op, idx, src1, idx))
		end
	end

	return (#parts > 0) and table.concat(parts, ' | ') or nil
end


function f(sender, address, LastDisassembleData, result, description)
    if not sender.syntaxHighlighting then
        return
    end
    local pid = getOpenedProcessID()
    if pid ~= procID then
        procID = pid
        allDisassemblerNotes = {}
    end
    local ads = tostring(address)
    local txt = LastDisassembleData.description
    if allDisassemblerNotes[ads] == nil or allDisassemblerNotes[ads].dss ~= result then
        local opcd = trim_str(LastDisassembleData["opcode"])
        if opcd then
            opcd = opcd:gsub("^rex%.[wrxbWRXB]+%s+", ""):gsub("^rex%s+", "")
        end
        if opcd == "lea" then
            txt = txt .. " || Load value in brackets into first operand"
        elseif opcd == "bswap" then
            local dst = disassemble(address)
            local extraField, instruction, bytes, addrStr = splitDisassembledString_fixDblMinus(dst)
            local op1 = string_match_t(instruction, "%s+(.+)")
            if op1 ~= nil then
                txt = txt .. " || Reverse byte order of " .. op1
            end
        		elseif opcd == 'shufps' or opcd == 'shufpd' or opcd == 'vshufps' or opcd == 'vshufpd' then
			local dst = disassemble(address)
			local extraField, instruction, bytes, addrStr = splitDisassembledString_fixDblMinus(dst)

			local is_vex = (opcd:sub(1, 1) == 'v')
			local dst_op, src1, src2, imm8

			if is_vex then
				dst_op = string_match_t(instruction, '%s+([^,]+),.+')
				src1   = string_match_t(instruction, '%s+[^,]+,([^,]+),.+')
				src2   = string_match_t(instruction, '%s+[^,]+,[^,]+,([^,]+),.+')
				imm8   = string_match_t(instruction, '%s+[^,]+,[^,]+,[^,]+,(.+)')
			else
				dst_op = string_match_t(instruction, '%s+([^,]+),.+')
				src1   = dst_op
				src2   = string_match_t(instruction, '%s+[^,]+,([^,]+),.+')
				imm8   = string_match_t(instruction, '%s+[^,]+,[^,]+,(.+)')
			end

			local imm = imm8 and tonumber(imm8, 16) or nil
			if imm ~= nil and dst_op and src1 and src2 then
				-- Convert signed/unsigned immediate to exact 0..255 byte
				local u8 = math_floor(imm) % 256
				if u8 < 0 then u8 = u8 + 256 end

				-- Extract 4 two-bit fields directly (bits 1:0, 3:2, 5:4, 7:6)
				local m0 = u8 % 4
				local m1 = math_floor(u8 / 4) % 4
				local m2 = math_floor(u8 / 16) % 4
				local m3 = math_floor(u8 / 64) % 4

				local is_ymm = (getOperandBits(dst_op) == 256)
				local shf_txt = ''

				if opcd == 'shufps' or opcd == 'vshufps' then
					shf_txt = string_format(
						'%s[0]:=%s[%d] | %s[1]:=%s[%d] | %s[2]:=%s[%d] | %s[3]:=%s[%d]',
						dst_op, src1, m0,
						dst_op, src1, m1,
						dst_op, src2, m2,
						dst_op, src2, m3
					)
					if is_ymm then
						shf_txt = shf_txt .. string_format(
							' || %s[4]:=%s[%d] | %s[5]:=%s[%d] | %s[6]:=%s[%d] | %s[7]:=%s[%d]',
							dst_op, src1, m0 + 4,
							dst_op, src1, m1 + 4,
							dst_op, src2, m2 + 4,
							dst_op, src2, m3 + 4
						)
					end
				else -- shufpd / vshufpd
					local b0 = u8 % 2
					local b1 = math_floor(u8 / 2) % 2
					shf_txt = string_format('%s[0]:=%s[%d] | %s[1]:=%s[%d]', dst_op, src1, b0, dst_op, src2, b1)
					if is_ymm then
						local b2 = math_floor(u8 / 4) % 2
						local b3 = math_floor(u8 / 8) % 2
						shf_txt = shf_txt .. string_format(' || %s[2]:=%s[%d] | %s[3]:=%s[%d]', dst_op, src1, b2 + 2, dst_op, src2, b3 + 2)
					end
				end

				txt = (txt ~= '' and (txt .. ' || ') or '') .. shf_txt
				end
        elseif shfs[opcd] ~= nil then -- shift / rotate
            local dst = disassemble(address)
            local extraField, instruction, bytes, addrStr = splitDisassembledString_fixDblMinus(dst)
            local ops1 = string_match_t(instruction, "%s+([^,]+),.+")
            local ops2 = string_match_t(instruction, "%s+[^,]+,(.+)")
            local imm = tonumber(ops2, 16)
            if imm ~= nil then -- immediate
                local op_bits = getOperandBits(ops1)
                local mask_bits = (op_bits == 64) and 6 or 5
                local n_s = toUnsigned(imm, mask_bits)
                txt = txt .. " || " .. shfs[opcd](n_s)
            elseif ops2 ~= nil then -- register (e.g., cl)
                txt = txt .. " || " .. shfs[opcd](ops2, true)
            end
        		elseif opcd == 'pshufd' or opcd == 'vpshufd' then
			local dst = disassemble(address)
			local extraField, instruction, bytes, addrStr = splitDisassembledString_fixDblMinus(dst)

			local dst_op, src1, imm8 = parseShuffle3Op(instruction)

			local imm = imm8 and tonumber(imm8, 16) or nil
			if imm ~= nil and dst_op and src1 then
				local u8 = math_floor(imm) % 256
				if u8 < 0 then u8 = u8 + 256 end

				local m0 = u8 % 4
				local m1 = math_floor(u8 / 4) % 4
				local m2 = math_floor(u8 / 16) % 4
				local m3 = math_floor(u8 / 64) % 4

				local shf_txt = string_format(
					'%s[0]:=%s[%d] | %s[1]:=%s[%d] | %s[2]:=%s[%d] | %s[3]:=%s[%d]',
					dst_op, src1, m0,
					dst_op, src1, m1,
					dst_op, src1, m2,
					dst_op, src1, m3
				)

				if getOperandBits(dst_op) == 256 then
					shf_txt = shf_txt .. string_format(
						' || %s[4]:=%s[%d] | %s[5]:=%s[%d] | %s[6]:=%s[%d] | %s[7]:=%s[%d]',
						dst_op, src1, m0 + 4,
						dst_op, src1, m1 + 4,
						dst_op, src1, m2 + 4,
						dst_op, src1, m3 + 4
					)
				end

				txt = (txt ~= '' and (txt .. ' || ') or '') .. shf_txt
			end
		elseif opcd == 'pshufb' or opcd == 'vpshufb' then
			local dst = disassemble(address)
			local extraField, instruction, bytes, addrStr = splitDisassembledString_fixDblMinus(dst)

			local is_vex = (opcd:sub(1, 1) == 'v')
			local dst_op, src1, mask_op

			if is_vex then
				dst_op  = string_match_t(instruction, '%s+([^,]+),.+')
				src1    = string_match_t(instruction, '%s+[^,]+,([^,]+),.+')
				mask_op = string_match_t(instruction, '%s+[^,]+,[^,]+,(.+)')
			else
				dst_op  = string_match_t(instruction, '%s+([^,]+),.+')
				src1    = dst_op
				mask_op = string_match_t(instruction, '%s+[^,]+,(.+)')
			end

			if dst_op and src1 and mask_op then
				local is_ymm = (getOperandBits(dst_op) == 256)
				local byte_count = is_ymm and 32 or 16
				local shf_txt = nil

				-- Check if mask_op references a static hex address inside [...] (e.g., "[0045A000]" or "xmmword ptr [7FF612345678]")
				local hex_addr = string_match(mask_op, '%[%s*([0-9a-fA-F]+)%s*%]')
				if hex_addr then
					local mem_addr = tonumber(hex_addr, 16)
					if mem_addr then
						local tbl = readBytes(mem_addr, byte_count, true)
						if tbl and #tbl == byte_count then
							local parts = {}
							for i = 1, byte_count do
								local b = tbl[i]
								local dst_idx = i - 1
								if b >= 128 then
									table.insert(parts, string_format('%s[%d]:=0', dst_op, dst_idx))
								else
									local src_idx = (b % 16) + ((i > 16) and 16 or 0)
									table.insert(parts, string_format('%s[%d]:=%s[%d]', dst_op, dst_idx, src1, src_idx))
								end
							end
							shf_txt = table.concat(parts, ' | ')
						end
					end
				end

				-- Fallback if mask is a register, dynamic offset [rax+10], or unreadable memory
				if not shf_txt then
					shf_txt = string_format(
						'For each byte i in [0..%d]: %s[i] := (%s[i] & 0x80) ? 0 : %s[%s[i] & 0x0F]',
						byte_count - 1, dst_op, mask_op, src1, mask_op
					)
				end

				txt = (txt ~= '' and (txt .. ' || ') or '') .. shf_txt
			end
		elseif opcd == 'pshuflw' or opcd == 'pshufhw' or opcd == 'vpshuflw' or opcd == 'vpshufhw' then
			local dst = disassemble(address)
			local extraField, instruction, bytes, addrStr = splitDisassembledString_fixDblMinus(dst)

			local dst_op, src1, imm8 = parseShuffle3Op(instruction)

			local imm = imm8 and tonumber(imm8, 16) or nil
			if imm ~= nil and dst_op and src1 then
				local u8 = math_floor(imm) % 256
				if u8 < 0 then u8 = u8 + 256 end

				local m0 = u8 % 4
				local m1 = math_floor(u8 / 4) % 4
				local m2 = math_floor(u8 / 16) % 4
				local m3 = math_floor(u8 / 64) % 4

				local is_high = (opcd == 'pshufhw' or opcd == 'vpshufhw')
				local is_ymm  = (getOperandBits(dst_op) == 256)
				local shf_txt = ''

				if is_high then
					-- Lower 4 words [0..3] unchanged; upper 4 words [4..7] shuffled
					shf_txt = string_format(
						'%s[0..3]:=%s[0..3] | %s[4]:=%s[%d] | %s[5]:=%s[%d] | %s[6]:=%s[%d] | %s[7]:=%s[%d]',
						dst_op, src1,
						dst_op, src1, m0 + 4,
						dst_op, src1, m1 + 4,
						dst_op, src1, m2 + 4,
						dst_op, src1, m3 + 4
					)
					if is_ymm then
						shf_txt = shf_txt .. string_format(
							' || %s[8..11]:=%s[8..11] | %s[12]:=%s[%d] | %s[13]:=%s[%d] | %s[14]:=%s[%d] | %s[15]:=%s[%d]',
							dst_op, src1,
							dst_op, src1, m0 + 12,
							dst_op, src1, m1 + 12,
							dst_op, src1, m2 + 12,
							dst_op, src1, m3 + 12
						)
					end
				else
					-- Lower 4 words [0..3] shuffled; upper 4 words [4..7] unchanged
					shf_txt = string_format(
						'%s[0]:=%s[%d] | %s[1]:=%s[%d] | %s[2]:=%s[%d] | %s[3]:=%s[%d] | %s[4..7]:=%s[4..7]',
						dst_op, src1, m0,
						dst_op, src1, m1,
						dst_op, src1, m2,
						dst_op, src1, m3,
						dst_op, src1
					)
					if is_ymm then
						shf_txt = shf_txt .. string_format(
							' || %s[8]:=%s[%d] | %s[9]:=%s[%d] | %s[10]:=%s[%d] | %s[11]:=%s[%d] | %s[12..15]:=%s[12..15]',
							dst_op, src1, m0 + 8,
							dst_op, src1, m1 + 8,
							dst_op, src1, m2 + 8,
							dst_op, src1, m3 + 8,
							dst_op, src1
						)
					end
				end

				txt = (txt ~= '' and (txt .. ' || ') or '') .. shf_txt
			end

		elseif ops[opcd] ~= nil then -- bitwise op
			local dst = disassemble(address)
			local extraField, instruction, bytes, addrStr = splitDisassembledString_fixDblMinus(dst)

			local ops1 = string_match_t(instruction, '%s+([^,]+),.+')
			local ops2 = string_match_t(instruction, '%s+[^,]+,([^,]+)')
			local ops3 = string_match_t(instruction, '%s+[^,]+,[^,]+,(.+)')
			local imm = ops2 and tonumber(ops2, 16) or nil

			if ops3 ~= nil then -- 3-operand VEX instruction (e.g., vxorps ymm0, ymm1, [addr])
				local sign_note = checkFloatSignMask(opcd, ops1, ops2, ops3)
				if sign_note then
					txt = (txt ~= '' and (txt .. ' || ') or '') .. sign_note
				else
					local txt1 = ops[opcd](false, nil, ops1, ops2, ops3)
					if ops1 and ops2 and ops3 and txt1 ~= '' then
						txt = (txt ~= '' and (txt .. ' || ') or '') .. txt1
					end
				end
			elseif imm == nil then -- 2-operand non-immediate (e.g., xorps xmm0, [addr])
				local sign_note = checkFloatSignMask(opcd, ops1, ops1, ops2)
				if sign_note then
					txt = (txt ~= '' and (txt .. ' || ') or '') .. sign_note
				else
					local txt1 = ops[opcd](false, nil, ops1, ops2)
					if ops1 ~= nil and ops2 ~= nil and txt1 ~= '' then
						txt = (txt ~= '' and (txt .. ' || ') or '') .. txt1
					end
				end
			else -- immediate
				local op_bits = getOperandBits(ops1)
				local bn
				if opcd == 'bt' or opcd == 'bts' or opcd == 'btr' or opcd == 'btc' then
					local mask_bits = (op_bits == 64) and 6 or ((op_bits == 16) and 4 or 5)
					bn = getBits(toUnsigned(imm, mask_bits), true)
				elseif op_bits == 64 then
					bn = getBits64Signed(imm)
				else
					bn = getBits(toUnsigned(imm, op_bits), true)
				end
				local txt1 = ops[opcd](true, bn, ops1, nil)
				if txt1 ~= '' then
					txt = (txt ~= '' and (txt .. ' || ') or '') .. txt1
				end
			end
        end
        allDisassemblerNotes[ads] = {dss = result, opcode = opcd, description = description, text = txt}
    else
        txt = allDisassemblerNotes[ads].text
    end
    local s = string_match(getComment(LastDisassembleData.address), "[^〈]%s〈")
    if s == nil then
        s = "〈"
    end
    setComment(LastDisassembleData.address, s .. txt .. "〉 %s")
    return result, description
end

visDis.OnPostDisassemble = f
