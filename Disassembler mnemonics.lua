-- Disassembler mnemonics - crabshank (strict)
local procID = getOpenedProcessID()

local string = string
local string_match = string.match
local string_format = string.format
local string_find = string.find

local function set(l)
    local t = {}
    for i = 1, #l do
        t[l[i]] = true
    end
    return t
end

local function splitDisassembledString_fixDblMinus(d)
    local extraField, instruction, bytes, address = splitDisassembledString(d)
    if instruction and instruction:find('--', 1, true) then
        instruction = instruction:gsub('%b[]', function(b)
            return (b:gsub('%-%-+(%x+)', '-%1'))
        end)
    end
    return extraField, instruction, bytes, address
end

local function trim(s)
    if s == nil then
        return ""
    end
    return string_match(s, "^()%s*$") and "" or string_match(s, "^%s*(.*%S)")
end

-- Comment delimiters as raw UTF-8 bytes: U+3008 and U+3009.
-- Escapes are immune to encoding damage in transit.
local CMT_OPEN  = '\227\128\136'   -- 〈
local CMT_CLOSE = '\227\128\137'   -- 〉

local function commentPrefix(cmt)
    if type(cmt) ~= 'string' or cmt == '' then return CMT_OPEN end
    local p = string_find(cmt, CMT_OPEN, 1, true)
    if p == nil then return CMT_OPEN end
    return cmt:sub(1, p + #CMT_OPEN - 1)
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

local function round(a, prec)
    return math.floor(a + 0.5 * prec)
end

local function getBits(num, asTable, paddTable)
    local x = {}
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
        local rest = num % 2
        table.insert(x, round(rest, 1e-15))
        num = (num - rest) / 2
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

-- ============================================================
-- TEMPLATE MECHANISM with off-screen backfill / lookahead
--
-- The view remains the source of truth. Off-screen lines are
-- recovered by decoding FORWARD from candidate earlier starts and
-- keeping only walks that land EXACTLY on a view boundary. That is
-- agreement with the view, not a second opinion.
-- ============================================================

local tpl = {}

local TPL_MAX = 8
local USE_COMMENT_CACHE = true
local USE_BACKFILL = false
local TPL_BACK = 48
local DEC_BUDGET = 600

local decodeCount = 0

local function sizeFromBytes(bs)
    if type(bs) ~= "string" then
        return nil
    end
    local n = 0
    for _ in bs:gmatch("%x%x") do
        n = n + 1
    end
    if n < 1 or n > 15 then
        return nil
    end
    return n
end

local function decodeAt(a)
    if type(a) ~= "number" or a <= 0 then
        return nil
    end
    decodeCount = decodeCount + 1

    local ok, d = pcall(disassemble, a)
    if not ok or type(d) ~= "string" then
        return nil
    end

    local oks, _, inst, bs = pcall(splitDisassembledString_fixDblMinus, d)
    if not oks or type(inst) ~= "string" then
        return nil
    end

    local sz = sizeFromBytes(bs)
    if sz == nil then
        local ok2, s2 = pcall(getInstructionSize, a)
        if ok2 and type(s2) == "number" and s2 > 0 then
            sz = s2
        end
    end
    if sz == nil then
        return nil
    end

    local mnem = inst:match("^%s*(%S+)") or ""
    mnem = mnem:lower()
    mnem = mnem:gsub('^rex%.[wrxb]+%s+', ''):gsub('^rex%s+', '')
    local ops = inst:match("^%s*%S+%s*(.*)$") or ""
    return {
        a = a,
        size = sz,
        mnem = mnem,
        ops = ops:gsub("{%a+}", ""),
        dss = d,
        bytes = bs
    }
end
tpl.decodeAt = decodeAt

local function walkForward(a0, stopAddr, maxN)
    local out, a = {}, a0
    for _ = 1, maxN do
        if a >= stopAddr then
            break
        end
        local r = decodeAt(a)
        if r == nil then
            return out, a, false
        end
        out[#out + 1] = r
        a = a + r.size
    end
    return out, a, (a == stopAddr)
end

local bfCache = {}

local function backfill(firstAddr, firstDss, want)
    local hit = bfCache[firstAddr]
    if hit ~= nil and hit.dss == firstDss and hit.want == want then
        return hit.lines, hit.nCand
    end

    decodeCount = 0
    local chains = {}

    for k = TPL_BACK, 1, -1 do
        if decodeCount > DEC_BUDGET then
            break
        end
        local start = firstAddr - k
        if start > 0 then
            local chain, _, synced = walkForward(start, firstAddr, TPL_MAX + 2)
            if synced and #chain > 0 then
                chains[#chains + 1] = chain
            end
        end
    end

    -- R5: refuse unless every syncing candidate agrees on the last `want` starts.
    if #chains == 0 then
        bfCache[firstAddr] = {dss = firstDss, want = want, lines = {}, nCand = 0}
        return {}, 0
    end

    local function tail(c)
        local t = {}
        for i = math.max(1, #c - want + 1), #c do
            t[#t + 1] = c[i].a
        end
        return table.concat(t, ",")
    end

    local ref = tail(chains[1])
    for i = 2, #chains do
        if tail(chains[i]) ~= ref then
            bfCache[firstAddr] = {dss = firstDss, want = want, lines = {}, nCand = -1}
            return {}, -1
        end
    end

    local best = chains[1]
    local lines = {}
    for i = math.max(1, #best - want + 1), #best do
        best[i].prov = "B"
        lines[#lines + 1] = best[i]
    end

    bfCache[firstAddr] = {dss = firstDss, want = want, lines = lines, nCand = #chains}
    return lines, #chains
end
tpl.backfill = backfill

function tpl.reset()
    bfCache = {}
    decodeCount = 0
end

---------------------------------------------------------------- operands

local function splitOps(s)
    local out, depth, buf = {}, 0, {}
    if type(s) ~= "string" then
        return out
    end

    for i = 1, #s do
        local c = s:sub(i, i)
        if c == "[" then
            depth = depth + 1
        elseif c == "]" then
            depth = depth - 1
        end

        if c == "," and depth == 0 then
            out[#out + 1] = trim(table.concat(buf))
            buf = {}
        else
            buf[#buf + 1] = c
        end
    end

    if #buf > 0 then
        out[#out + 1] = trim(table.concat(buf))
    end
    return out
end

local function recOps(rec)
    if rec.o == nil then
        rec.o = splitOps(rec.ops or "")
    end
    return rec.o
end

local function immOf(o)
    if type(o) ~= "string" then
        return nil
    end
    o = trim(o)
    if o == "" then
        return nil
    end

    local neg = false
    if o:sub(1, 1) == "-" then
        neg = true
        o = o:sub(2)
    end

    o = o:gsub("^0[xX]", "")
    if o == "" or not o:match("^%x+$") then
        return nil
    end

    local v = tonumber(o, 16)
    if v == nil then
        return nil
    end
    return neg and -v or v
end

local function isMem(o)
    return type(o) == "string" and o:find("[", 1, true) ~= nil
end

local function normHexLit(tok)
    local t = tok:gsub("^0+", "")
    if t == "" then
        t = "0"
    end
    return "0x" .. t
end

-- Rewrite ONLY complete hex literals that stand alone after + or -,
-- or that constitute the whole expression.
--
-- The trailing ([%w_]*) capture is what protects register names:
--   +bx  -> %x+ takes 'b', tail 'x'  -> unchanged
--   +ax  -> %x+ takes 'a', tail 'x'  -> unchanged
--   +ch  -> %x+ takes 'c', tail 'h'  -> unchanged
--   +dl  -> %x+ takes 'd', tail 'l'  -> unchanged
--   +bh  -> %x+ takes 'b', tail 'h'  -> unchanged
--   +sil -> 's' is not a hex digit, so no match at all
--
-- It also protects module/symbol text, because nothing before
-- 'PES2021' is a '+' or '-'.
local function normHexInExpr(s)
    if type(s) ~= "string" or s == "" then
        return s
    end

    -- Whole expression is a bare literal: [00401000]
    local whole = s:match("^%s*(%x+)%s*$")
    if whole ~= nil then
        return normHexLit(whole)
    end

    -- Literal after + or -, with nothing word-like after it.
    s =
    s:gsub(
    "([%+%-]%s*)(%x+)([%w_]*)",
    function(pre, hex, tail)
        if tail ~= "" then
            return pre .. hex .. tail
        end
        return pre .. normHexLit(hex)
    end
    )

    return s
end

local function tgtText(s)
    return normHexInExpr(trim(s))
end

local function memInnerRaw(o)
    local b = o:match("%b[]")
    return b and b:sub(2, -2) or nil
end

local function memInner(o)
    return normHexInExpr(memInnerRaw(o))
end

local MEMW_ORDERED = {
    {'zmmword ptr', 64}, {'ymmword ptr', 32}, {'xmmword ptr', 16},
    {'dqword ptr', 16}, {'oword ptr', 16}, {'tbyte ptr', 10},
    {'qword ptr', 8},   {'dword ptr', 4},   {'word ptr', 2}, {'byte ptr', 1},
    {'zmmword', 64}, {'ymmword', 32}, {'xmmword', 16},
    {'dqword', 16},  {'oword', 16},
    {'qword', 8},    {'dword', 4},    {'word', 2}, {'byte', 1},
}

local function memWidth(o)
    if type(o) ~= 'string' then return nil end
    local lo = o:lower()
    for i = 1, #MEMW_ORDERED do
        if lo:find(MEMW_ORDERED[i][1], 1, true) then
            return MEMW_ORDERED[i][2]
        end
    end
    return nil
end

---------------------------------------------------------------- registers

local REG = {}

local function addR(nm, fam, w, lo, hi, kind, full)
    REG[nm] = {fam = fam, w = w, lo = lo, hi = hi, kind = kind or "int", full = full}
end

do
    local g = {
        {"a", "RAX", "EAX", "AX", "AL", "AH"},
        {"b", "RBX", "EBX", "BX", "BL", "BH"},
        {"c", "RCX", "ECX", "CX", "CL", "CH"},
        {"d", "RDX", "EDX", "DX", "DL", "DH"},
        {"si", "RSI", "ESI", "SI", "SIL"},
        {"di", "RDI", "EDI", "DI", "DIL"},
        {"bp", "RBP", "EBP", "BP", "BPL"},
        {"sp", "RSP", "ESP", "SP", "SPL"}
    }

    for i = 1, #g do
        local f, a, b, c, d, h = g[i][1], g[i][2], g[i][3], g[i][4], g[i][5], g[i][6]
        addR(a, f, 8, 0, 7, "int", true)
        addR(b, f, 4, 0, 3, "int", true)
        addR(c, f, 2, 0, 1, "int", false)
        if d then
            addR(d, f, 1, 0, 0, "int", false)
        end
        if h then
            addR(h, f, 1, 1, 1, "int", false)
        end
    end

    for i = 8, 15 do
        local f = "r" .. i
        addR("R" .. i, f, 8, 0, 7, "int", true)
        addR("R" .. i .. "D", f, 4, 0, 3, "int", true)
        addR("R" .. i .. "W", f, 2, 0, 1, "int", false)
        addR("R" .. i .. "B", f, 1, 0, 0, "int", false)
    end

    addR("RIP", "ip", 8, 0, 7, "int", true)
    addR("EIP", "ip", 4, 0, 3, "int", true)

    for i = 0, 31 do
        addR("XMM" .. i, "x" .. i, 16, 0, 15, "vec", true)
        addR("YMM" .. i, "x" .. i, 32, 0, 31, "vec", true)
        addR("ZMM" .. i, "x" .. i, 64, 0, 63, "vec", true)
    end
end

local function ri(o)
    if type(o) ~= "string" then
        return nil
    end
    return REG[trim(o):upper()]
end

local function fam(o)
    local r = ri(o)
    return r and r.fam or nil
end

local function isReg(o)
    return ri(o) ~= nil
end

-- CE's formatter glues the imm8 onto the preceding operand for the
-- 0F 70 / 0F C6 shuffle group, with no comma and no space:
--   pshufd xmm3,xmm1000   means   xmm3, xmm10, 00
-- Peel exactly two trailing hex digits, and only accept the split when
-- the remainder is a real register or a bracketed memory operand.
local function shuffleOps(rec)
    local o = recOps(rec)
    local n = #o
    if n < 2 then return o end

    local last = o[n]
    if immOf(last) ~= nil then return o end   -- already a clean immediate

    local head, imm = last:match('^(.-)%s*(%-?%x%x)$')
    if head == nil then return o end
    head = trim(head)
    if head == '' then return o end
    if ri(head) == nil and not isMem(head) then return o end

    local out = {}
    for i = 1, n - 1 do out[i] = o[i] end
    out[n]     = head
    out[n + 1] = imm
    return out
end

local VOLATILE =
set {
    "a",
    "c",
    "d",
    "r8",
    "r9",
    "r10",
    "r11",
    "x0",
    "x1",
    "x2",
    "x3",
    "x4",
    "x5"
}

---------------------------------------------------------------- cell names
-- NO version counters. One canonical name per register family: the 64-bit
-- register (or xmmN for vectors). The TYPE carries the access width and a
-- slice carries the byte range, so `u32 rax` and `rax[0..1]` refer to the
-- same storage without inventing an identity the bytes do not contain.

local FAMREG = {
    a = "rax",
    b = "rbx",
    c = "rcx",
    d = "rdx",
    si = "rsi",
    di = "rdi",
    bp = "rbp",
    sp = "rsp",
    ip = "rip"
}
for i = 8, 15 do
    FAMREG["r" .. i] = "r" .. i
end
for i = 0, 31 do
    FAMREG["x" .. i] = "xmm" .. i
end

local function cell(o)
    local r = ri(o)
    if r == nil then
        return tostring(o)
    end
    return FAMREG[r.fam] or tostring(o)
end

local V = {
    of = cell,
    def = cell,
    reset = function()
    end
}

local TY = {
    [1] = "u8",
    [2] = "u16",
    [4] = "u32",
    [8] = "u64",
    [16] = "v128",
    [32] = "v256",
    [64] = "v512"
}

local function tyOf(w)
    return TY[w] or ("u" .. (w * 8))
end

local function sliceTxt(r)
    if r.lo == r.hi then
        return "[" .. r.lo .. "]"
    end
    return "[" .. r.lo .. ".." .. r.hi .. "]"
end

local function dstExpr(o, forceFull)
    local r = ri(o)

    if r == nil then
        -- Memory destination: type it and normalise the address exactly as
        -- srcExpr does, so both sides of the assignment speak the same way.
        if isMem(o) then
            local w = memWidth(o)
            if w ~= nil then
                return tyOf(w) .. '[' .. memInner(o) .. ']', nil
            end
        end
        return tostring(o), nil
    end

    if r.full then
        local nm = V.def(o)
        -- A 32-bit GPR write defines ALL 64 bits: the upper half is zeroed.
        if r.kind == 'int' and r.w == 4 then
            return 'u64 ' .. nm, nm
        end
        return tyOf(r.w) .. ' ' .. nm, nm
    end

    local nm = V.of(o)
    return nm .. sliceTxt(r), nm
end

local function srcExpr(o)
    local r = ri(o)
    if r then
        local nm = cell(o)
        if r.full then
            return nm
        end
        return nm .. sliceTxt(r)
    end

    if isMem(o) then
        local w = memWidth(o)
        if w == nil then
            error("unknown memory width")
        end -- R2: no default
        return tyOf(w) .. "[" .. memInner(o) .. "]"
    end

    local v = immOf(o)
    if v then
        if v >= 0 then
            return string_format("0x%X", v)
        else
            return string_format("-0x%X", -v)
        end
    end

    if type(o) == "string" and o ~= "" then
        return o
    end
    error("unresolved operand")
end

local function rawSrc(o)
    local ok, s = pcall(srcExpr, o)
    if ok and type(s) == "string" and s ~= "" then
        return s
    end
    return tostring(o)
end

local COMPARE_SRC_STYLE = "slice" -- 'slice', 'typed', or 'original'

local function srcExprWidth(o)
    local r = ri(o)

    if r then
        local nm = cell(o)

        if COMPARE_SRC_STYLE == "original" then
            return trim(o)
        end

        if r.full then
            if COMPARE_SRC_STYLE == "typed" then
                return tyOf(r.w) .. " " .. nm
            end

            if COMPARE_SRC_STYLE == "slice" and r.w < 8 then
                return nm .. sliceTxt(r)
            end

            return nm
        end

        return nm .. sliceTxt(r)
    end

    return srcExpr(o)
end

-- Typed source with explicit byte extent: u32 r11[0..3], u8 rbx[1].
-- The slice is what distinguishes bl from bh; the type alone cannot.
local function typedSrc(o)
    local r = ri(o)
    if r == nil or r.kind ~= 'int' then
        return srcExprWidth(o)
    end
    local t = tyOf(r.w) .. ' ' .. cell(o)
    if r.w < 8 then
        t = t .. sliceTxt(r)
    end
    return t
end

-- Signed typed source: i32 r10[0..3]. Mirrors typedSrc, which is unsigned.
local function typedSrcI(o)
    local r = ri(o)
    if r == nil or r.kind ~= 'int' then return typedSrc(o) end
    local t = 'i' .. (r.w * 8) .. ' ' .. cell(o)
    if r.w < 8 then t = t .. sliceTxt(r) end
    return t
end

local function memTyped(width, o)
    local inner = memInner(o)
    if inner == nil then return nil end
    return tyOf(width) .. '[' .. inner .. ']'
end

-- Stride is a fact from the SIB scale; element size is an inference.
local function strideNote(o)
    if not isMem(o) then return '' end
    local inner = memInnerRaw(o)
    if inner == nil then return '' end
    local sc = inner:match('%*(%d)')
    if sc == nil then return '' end
    return '; stride ' .. sc .. ' bytes (SIB scale); element size inferred'
end

local function gprWiden(expr, destOperand)
    local r = ri(destOperand)
    if r ~= nil and r.kind == 'int' and r.w == 4 then
        return 'zx(' .. expr .. ')'
    end
    return expr
end

local function widthFromBytes(bs)
    if type(bs) ~= 'string' then return nil end
    local b = {}
    for h in bs:gmatch('%x%x') do b[#b + 1] = tonumber(h, 16) end
    if #b == 0 then return nil end

    local p66, rexw, i = false, false, 1
    while i <= #b do
        local v = b[i]
        if v == 0x66 then
            p66 = true
        elseif v == 0xF2 or v == 0xF3 or v == 0x2E or v == 0x3E
        or v == 0x26 or v == 0x36 or v == 0x64 or v == 0x65 then
            -- rep / segment prefixes: keep scanning
        elseif v >= 0x40 and v <= 0x4F then
            rexw = (v % 16) >= 8
        else
            break
        end
        i = i + 1
    end

    local op = b[i]
    if op == nil then return nil end

    local function wide()
        if rexw then return 8 end
        if p66 then return 2 end
        return 4
    end

    -- Operand is 8-bit regardless of 66 / REX.W.
    if op == 0xFE or op == 0xF6 or op == 0x80
    or op == 0xD0 or op == 0xC0 or op == 0xD2
    or op == 0x88 or op == 0x8A or op == 0x84 or op == 0x86
    or op == 0xC6 or (op >= 0xB0 and op <= 0xB7) then
        return 1
    end

    -- Operand width from 66 / REX.W. 0x83 sign-extends an imm8 to THIS
    -- width, which is why the opcode is authoritative, not the digit count.
    if op == 0xFF or op == 0xF7 or op == 0x81 or op == 0x83
    or op == 0xD1 or op == 0xC1 or op == 0xD3
    or op == 0x89 or op == 0x8B or op == 0x85 or op == 0x87
    or op == 0xC7 or op == 0x69 or op == 0x6B
    or (op >= 0xB8 and op <= 0xBF) then
        return wide()
    end

    -- Standard ALU group: ADD OR ADC SBB AND SUB XOR CMP.
    -- base+0 = r/m8,r8   base+1 = r/m,r   base+2 = r8,r/m8   base+3 = r,r/m
    if op < 0x40 then
        local lo = op % 8
        if lo == 0 or lo == 2 then return 1 end
        if lo == 1 or lo == 3 then return wide() end
    end

    return nil
end

-- Bit width of an operand, for width-carrying casts.
local function operandBits(o, rec)
    local r = ri(o)
    if r ~= nil then return r.w * 8 end
    if isMem(o) then
        local w = memWidth(o) or widthFromBytes(rec and rec.bytes)
        if w ~= nil then return w * 8 end
    end
    return nil
end

local function maskCount(imm, destOperand, rec)
    local bits = operandBits(destOperand, rec)
    local m = (bits == 64) and 63 or 31
    return imm % (m + 1)
end

-- i32(x) / u64(x). Width is passed in so an immediate can inherit it.
local function castW(o, bits, signed)
    if bits == nil then return nil end
    return (signed and 'i' or 'u') .. bits .. '(' .. srcExprWidth(o) .. ')'
end

local function truncNote(destOperand)
    local r = ri(destOperand)
    if r ~= nil and r.kind == 'int' and r.w < 8 then
        return '; truncated to ' .. (r.w * 8) .. ' bits'
    end
    return ''
end

-- Join a binary operator to an operand without producing "- -0x22".
local function binop(lhs, op, rhs)
    if (op == '-' or op == '+')
    and type(rhs) == 'string' and rhs:sub(1, 1) == '-' then
        return lhs .. ' ' .. op .. ' (' .. rhs .. ')'
    end
    return lhs .. ' ' .. op .. ' ' .. rhs
end

local function floatMemTy(m)
    if m:find("ss", 1, true) or m:find("ps", 1, true) then
        return "f32"
    end
    return "f64"
end

local function floatSrc(o, m)
    if isMem(o) then
        return floatMemTy(m) .. "[" .. memInner(o) .. "]"
    end
    return srcExpr(o)
end

local function scalarSrc(o, lw)
    local r = ri(o)

    if r ~= nil and r.kind == "vec" then
        return cell(o) .. "[0.." .. (lw - 1) .. "]"
    end

    if isMem(o) then
        local ty = lw == 4 and "f32" or "f64"
        return ty .. "[" .. (memInner(o) or "?") .. "]"
    end

    return rawSrc(o)
end

---------------------------------------------------------------- flags

local ALL6 = {"c", "z", "s", "o", "p", "a"}
local FW = {}

local function fw(l, f)
    for i = 1, #l do
        FW[l[i]] = set(f)
    end
end

fw({"add", "sub", "adc", "sbb", "cmp", "neg"}, ALL6)
fw({"and", "or", "xor", "test"}, {"c", "z", "s", "o", "p"})
fw({"inc", "dec"}, {"z", "s", "o", "p", "a"})
--fw({"shl", "shr", "sar", "sal"}, {"c", "z", "s", "o", "p"})
--fw({"rol", "ror", "rcl", "rcr"}, {"c", "o"})
fw({"imul", "mul"}, {"c", "o"})
fw({"bsf", "bsr"}, {"z"})
--fw({"popcnt"}, {"c", "z"})
fw({"lzcnt", "tzcnt"}, {"c", "z"})
--fw({"bt", "bts", "btr", "btc"}, {"c"})
--fw({"shld", "shrd"}, {"c", "z", "s", "o", "p"})
fw({"comiss", "comisd", "ucomiss", "ucomisd"}, {"c", "z", "s", "o", "p", "a"})

-- Flags left UNDEFINED. Treated as written, because undefined ~= preserved.
local UNDEF = {}

local function ud(l, f)
    for i = 1, #l do
        UNDEF[l[i]] = set(f)
    end
end

ud({"imul", "mul"}, {"z", "s", "p", "a"})
ud({"bsf", "bsr"}, {"c", "s", "o", "p", "a"})
--ud({"shl", "shr", "sar", "sal", "shld", "shrd"}, {"o"})
--ud({"rol", "ror", "rcl", "rcr"}, {"o"})
ud({"lzcnt", "tzcnt"}, {"s", "o", "p", "a"})
--ud({"bt", "bts", "btr", "btc"}, {"z", "s", "o", "p", "a"})
--ud({"ptest", "vptest"}, {"s", "o", "p", "a"})
fw({'andn'}, {'c', 'z', 's', 'o'})
ud({'andn'}, {'p', 'a'})

--FW["ptest"] = set {"c", "z"}
--FW["vptest"] = set {"c", "z"}

-- Whitelist: mnemonics KNOWN not to touch EFLAGS. Anything else is hostile.
local NOFLAGS =
set {
    "mov",
    "movzx",
    "movsx",
    "movsxd",
    "lea",
    "push",
    "pop",
    "nop",
    "ud2",
    "int3",
    "ret",
    "retn",
    "retf",
    "leave",
    "bswap",
    "xchg",
    "not",
    "cdq",
    "cqo",
    "cbw",
    "cwde",
    "cdqe",
    "cwd",
    "movss",
    "movsd",
    "movaps",
    "movups",
    "movapd",
    "movupd",
    "movdqa",
    "movdqu",
    "movd",
    "movq",
    "movmskps",
    "movmskpd",
    "pmovmskb",
    "pxor",
    "por",
    "pand",
    "xorps",
    "xorpd",
    "andps",
    "andpd",
    "orps",
    "orpd",
    "addps",
    "addpd",
    "subps",
    "subpd",
    "mulps",
    "mulpd",
    "divps",
    "divpd",
    "minps",
    "maxps",
    "minpd",
    "maxpd",
    "paddb",
    "paddw",
    "paddd",
    "paddq",
    "psubb",
    "psubw",
    "psubd",
    "psubq",
    "pcmpeqb",
    "pcmpeqw",
    "pcmpeqd",
    "pcmpeqq",
    "pcmpgtb",
    "pcmpgtw",
    "pcmpgtd",
    "pcmpgtq",
    "pshufd",
    "pshuflw",
    "pshufhw",
    "shufps",
    "shufpd",
    "unpcklps",
    "unpckhps",
    "unpcklpd",
    "unpckhpd",
    "punpcklwd",
    "punpckhwd",
    "punpckldq",
    "punpckhdq",
    "punpcklqdq",
    "punpckhqdq",
    "vpxor",
    "vxorps",
    "vxorpd",
    "vpand",
    "vpandn",
    "vpor",
    "vaddps",
    "vaddpd",
    "vsubps",
    "vsubpd",
    "vmulps",
    "vmulpd",
    "vdivps",
    "vdivpd",
    "vminps",
    "vmaxps",
    "vminpd",
    "vmaxpd",
    "vmovss",
    "vmovsd",
    "vmovaps",
    "vmovups",
    "vmovapd",
    "vmovupd",
    "vmovdqa",
    "vmovdqu",
    "vmovd",
    "vmovq",
    "vpshufd",
    "vpshuflw",
    "vpshufhw",
    "vshufps",
    "vshufpd",
    "vunpcklps",
    "vunpckhps",
    "vunpcklpd",
    "vunpckhpd",
    "vpcmpeqb",
    "vpcmpeqw",
    "vpcmpeqd",
    "vpcmpeqq",
    "vpcmpgtb",
    "vpcmpgtw",
    "vpcmpgtd",
    "vpcmpgtq",
    "vpmovmskb",
    "vmovmskps",
    "vmovmskpd",
    'pandn', 'andnps', 'andnpd', 'vandnps', 'vandnpd'
}

local CC = {
    o = {"o"},
    no = {"o"},
    b = {"c"},
    c = {"c"},
    nae = {"c"},
    ae = {"c"},
    nb = {"c"},
    nc = {"c"},
    e = {"z"},
    z = {"z"},
    ne = {"z"},
    nz = {"z"},
    be = {"c", "z"},
    na = {"c", "z"},
    a = {"c", "z"},
    nbe = {"c", "z"},
    s = {"s"},
    ns = {"s"},
    p = {"p"},
    pe = {"p"},
    np = {"p"},
    po = {"p"},
    l = {"s", "o"},
    nge = {"s", "o"},
    ge = {"s", "o"},
    nl = {"s", "o"},
    le = {"z", "s", "o"},
    ng = {"z", "s", "o"},
    g = {"z", "s", "o"},
    nle = {"z", "s", "o"}
}

local CCEXPR = {
    o = "fl.of",
    no = "not fl.of",
    b = "fl.cf",
    c = "fl.cf",
    nae = "fl.cf",
    ae = "not fl.cf",
    nb = "not fl.cf",
    nc = "not fl.cf",
    e = "fl.zf",
    z = "fl.zf",
    ne = "not fl.zf",
    nz = "not fl.zf",
    be = "(fl.cf or fl.zf)",
    na = "(fl.cf or fl.zf)",
    a = "(not fl.cf and not fl.zf)",
    nbe = "(not fl.cf and not fl.zf)",
    s = "fl.sf",
    ns = "not fl.sf",
    p = "fl.pf",
    pe = "fl.pf",
    np = "not fl.pf",
    po = "not fl.pf",
    l = "(fl.sf ~= fl.of)",
    nge = "(fl.sf ~= fl.of)",
    ge = "(fl.sf == fl.of)",
    nl = "(fl.sf == fl.of)",
    le = "(fl.zf or fl.sf ~= fl.of)",
    ng = "(fl.zf or fl.sf ~= fl.of)",
    g = "(not fl.zf and fl.sf == fl.of)",
    nle = "(not fl.zf and fl.sf == fl.of)"
}

local CCOP = {
    b = "<",
    c = "<",
    nae = "<",
    ae = ">=",
    nb = ">=",
    nc = ">=",
    e = "==",
    z = "==",
    ne = "~=",
    nz = "~=",
    be = "<=",
    na = "<=",
    a = ">",
    nbe = ">",
    l = "<",
    nge = "<",
    ge = ">=",
    nl = ">=",
    le = "<=",
    ng = "<=",
    g = ">",
    nle = ">"
}

local SIGNED = set {"l", "nge", "ge", "nl", "le", "ng", "g", "nle", "s", "ns", "o", "no"}

local function ccOf(m)
    m = m:lower()
    local s = m:match("^j(.+)$") or m:match("^set(.+)$") or m:match("^cmov(.+)$")
    if s and CC[s] then
        return s
    end
    return nil
end

local DESTW =
set {
    "mov",
    "movzx",
    "movsx",
    "movsxd",
    "lea",
    "add",
    "sub",
    "and",
    "or",
    "xor",
    "adc",
    "sbb",
    "inc",
    "dec",
    "neg",
    "not",
    "shl",
    "shr",
    "sar",
    "sal",
    "rol",
    "ror",
    "imul",
    "popcnt",
    "lzcnt",
    "tzcnt",
    "bsf",
    "bsr",
    "bswap",
    "xadd",
    "movss",
    "movsd",
    "movaps",
    "movups",
    "movdqa",
    "movdqu",
    "pxor",
    "xorps",
    "xorpd",
    "andps",
    "andpd",
    "orps",
    "addps",
    "addpd",
    "mulps",
    "mulpd",
    "subps",
    "subpd",
    "shufps",
    "shufpd",
    "pshufd",
    "movd",
    "movq",
    "cvtsi2ss",
    "cvtsi2sd",
    "cvtss2sd",
    "cvtsd2ss",
    "vmovss",
    "vmovsd",
    "vmovaps",
    "vmovups",
    "vmovdqa",
    "vmovdqu",
    "vpxor",
    "vxorps",
    "vxorpd",
    "vpand",
    "vpor",
    "vaddps",
    "vaddpd",
    "vsubps",
    "vsubpd",
    "vmulps",
    "vmulpd",
    "vpshufd",
    "vpshuflw",
    "vpshufhw",
    "vshufps",
    "vshufpd",
    "vpcmpeqb",
    "vpcmpeqw",
    "vpcmpeqd",
    "vpcmpeqq",
    "vpcmpgtb",
    "vpcmpgtw",
    "vpcmpgtd",
    "vpcmpgtq",
    'pandn', 'andn', 'vandnps', 'vandnpd'
}

do
    local scalarArithMnems = {
        "addss",
        "subss",
        "mulss",
        "divss",
        "addsd",
        "subsd",
        "mulsd",
        "divsd",
        "vaddss",
        "vsubss",
        "vmulss",
        "vdivss",
        "vaddsd",
        "vsubsd",
        "vmulsd",
        "vdivsd",
        'sqrtss', 'sqrtsd', 'vsqrtss', 'vsqrtsd'
    }

    for i = 1, #scalarArithMnems do
        local m = scalarArithMnems[i]
        DESTW[m] = true
        NOFLAGS[m] = true
    end
end

do
    local packedUnary = {
        'sqrtps','sqrtpd','rcpps','rsqrtps',
        'vsqrtps','vsqrtpd','vrcpps','vrsqrtps',
        'divps','divpd','vdivps','vdivpd',
        'minps','maxps','minpd','maxpd',
        'vminps','vmaxps','vminpd','vmaxpd'
    }
    for i = 1, #packedUnary do
        DESTW[packedUnary[i]]   = true
        NOFLAGS[packedUnary[i]] = true
    end
end

local TWO_DEST = set {"xchg", "xadd", "cmpxchg"}
local NO_WRITE =
set {
    "cmp",
    "test",
    "push",
    "nop",
    "ud2",
    "int3",
    "ret",
    "retn",
    "retf",
    "bt"
}

    local STRING_STEMS =
    set {
        "movs",
        "cmps",
        "stos",
        "lods",
        "scas",
        "ins",
        "outs"
    }

    local STRING_WIDTHS = {
        b = 1,
        w = 2,
        d = 4,
        q = 8
    }

    local STRING_PREFIXES =
    set {
        "rep",
        "repe",
        "repz",
        "repne",
        "repnz"
    }

local ALL6SET = set(ALL6)

-- Anything that ends the linear execution sequence, or whose flag effect
-- is not a function of its operands. Reasoning across it is unsound
-- regardless of what the flag tables say.
--
-- SYSCALL: RFLAGS := RFLAGS AND NOT(IA32_FMASK). Which flags survive is a
--   function of an MSR, not of the instruction. SYSRET loads RFLAGS from
--   R11 under a mask. IRET* restores RFLAGS from the stack. None is
--   resolvable statically, and all transfer control.
--
-- This test runs BEFORE any table lookup in flagsLive, famLive and
-- nearestResolvableFlagWriter. That precedence is what makes it safe for
-- 'ud2' and 'int3' to also appear in NOFLAGS.
local FLAG_BARRIER = set{
    'syscall','sysret','sysenter','sysexit',
    'iret','iretd','iretq',
    'int','int1','into','ud2','int3',
    'aaa','aad','aam','aas','daa','das','bound','pusha','popa','arpl'
}

do
    -- Corrections to held entries.
    FW['popcnt'] = ALL6SET;  UNDEF['popcnt'] = nil
    for _, m in ipairs{'ptest','vptest','vtestps','vtestpd'} do
        FW[m] = ALL6SET;  UNDEF[m] = nil
    end
    for _, m in ipairs{'bt','bts','btr','btc'} do
        FW[m]    = set{'c'}
        UNDEF[m] = set{'o','s','a','p'}      -- ZF UNCHANGED
    end

    -- All six undefined.
    for _, m in ipairs{'div','idiv'} do UNDEF[m] = ALL6SET end

    -- All six written.
    for _, m in ipairs{'cmpxchg','xadd','rdrand','rdseed','popfq','popf'} do
        FW[m] = ALL6SET
    end
    -- PCMPxSTRx: AF/PF held UNDEFINED pending verification.
    for _, m in ipairs{'pcmpistri','pcmpistrm','pcmpestri','pcmpestrm'} do
        FW[m] = set{'c','z','s','o'};  UNDEF[m] = set{'a','p'}
    end

    -- ZF only; the other five explicitly unchanged.
    for _, m in ipairs{'cmpxchg8b','cmpxchg16b','verr','verw','lar','lsl'} do
        FW[m] = set{'z'}
    end

    -- Single-flag writers.
    FW['adcx'] = set{'c'};  FW['adox'] = set{'o'}
    for _, m in ipairs{'clc','stc','cmc'} do FW[m] = set{'c'} end
    FW['sahf'] = set{'c','p','a','z','s'}    -- OF unchanged

    -- x87 compares: vendor conflict on OF/SF/AF -> treat as undefined.
    for _, m in ipairs{'fcomi','fucomi','fcomip','fucomip'} do
        FW[m] = set{'c','z','p'};  UNDEF[m] = set{'o','s','a'}
    end

    -- BMI: partial writers.
    FW['bextr'] = set{'c','o','z'};  UNDEF['bextr'] = set{'s','a','p'}
    for _, m in ipairs{'blsi','blsmsk','blsr','bzhi'} do
        FW[m] = set{'c','o','s','z'};  UNDEF[m] = set{'a','p'}
    end

    -- Flag-free.
    for _, m in ipairs{'cld','std','cli','sti','lahf','pushfq','pushf',
                       'pdep','pext','mulx','shlx','shrx','sarx','rorx'} do
        NOFLAGS[m] = true
    end

    -- Destination writers, for famLive.
    for _, m in ipairs{'cmpxchg','xadd','adcx','adox','sahf','lahf','lar','lsl',
                       'bextr','blsi','blsmsk','blsr','bzhi','pdep','pext',
                       'mulx','shlx','shrx','sarx','rorx','rdrand','rdseed',
                       'pcmpistri','pcmpestri','bts','btr','btc'} do
        DESTW[m] = true
    end
    -- Write no register at all.
    for _, m in ipairs{'verr','verw','clc','stc','cmc','cld','std','cli','sti',
                       'pushfq','pushf','popfq','popf'} do
        NO_WRITE[m] = true
    end
end

local SHIFTOPS = set{'shl','sal','shr','sar','shld','shrd'}
local ROTOPS   = set{'rol','ror','rcl','rcr'}

local function immShiftCount(rec)
    local o = recOps(rec)
    if #o < 2 then return nil end
    local n = immOf(o[#o])
    if n == nil then return nil end
    return maskCount(n, o[1], rec)
end

-- Returns written, undefined, known. A variable count is treated as the
-- worst case: OF may be undefined, so it is reported as undefined.
local function flagSets(rec)
    local m = rec.mnem

    if SHIFTOPS[m] then
        local k = immShiftCount(rec)

        if k == 0 then return nil, nil, true end

        -- Variable count (CL): the count is unknown, so every flag is
        -- potentially undefined. Worst case, and honest.
        if k == nil then return nil, ALL6SET, true end

        local o    = recOps(rec)
        local bits = operandBits(o[1], rec)
        -- Unknown width is treated as "at or beyond" (conservative).
        local wide = (bits == nil) or (k >= bits)

        if m == 'shld' or m == 'shrd' then
            -- Beyond the operand size the RESULT is undefined, so the
            -- flags derived from it are undefined too.
            if wide then return nil, ALL6SET, true end
            if k == 1 then return set{'c','o','s','z','p'}, set{'a'}, true end
            return set{'c','s','z','p'}, set{'o','a'}, true
        end

        -- A 1-bit shift always has a defined CF, whatever the width.
        if k == 1 then return set{'c','o','s','z','p'}, set{'a'}, true end

        -- SHL/SAL/SHR: CF undefined when the masked count reaches the
        -- operand width. The result is still zero, so SF/ZF/PF are defined.
        -- SAR is exempt: CF is the sign bit for any non-zero count.
        if wide and m ~= 'sar' then
            return set{'s','z','p'}, set{'c','o','a'}, true
        end

        return set{'c','s','z','p'}, set{'o','a'}, true
    end

    if ROTOPS[m] then
        local k = immShiftCount(rec)
        if k == 0 then return nil, nil, true end
        -- SF/ZF/AF/PF are unchanged for EVERY count, including unknown,
        -- so only CF and OF need conservative treatment.
        if k == 1 then return set{'c','o'}, nil, true end
        return set{'c'}, set{'o'}, true
    end

    if m == 'lock' then
        local raw  = trim(rec.ops)
        local real = raw:match('^(%a+)')
        if real then
            return flagSets({mnem = real:lower(), ops = trim(raw:sub(#real + 1))})
        end
        return ALL6SET, ALL6SET, true
    end

    if STRING_PREFIXES[m] then
        local base = trim(rec.ops):match('^(%a+)')
        if base then
            local stem = base:lower():sub(1, -2)
            if stem == 'cmps' or stem == 'scas' then return ALL6SET, nil, true end
            if STRING_STEMS[stem] then return nil, nil, true end
        end
        return ALL6SET, ALL6SET, true
    end

    if m == 'cmpsd' then
        if trim(rec.ops) ~= '' then return nil, nil, true end
        return ALL6SET, nil, true
    end

    local f, u = FW[m], UNDEF[m]
    return f, u, (f ~= nil or u ~= nil or NOFLAGS[m] == true)
end

local function flagsLive(w, s, e, need)
    for i = s + 1, e - 1 do
        local rec = w[i]
		local m = rec.mnem

        if m == 'call' or m == 'jmp'
        or m == 'ret' or m == 'retn' or m == 'retf'
        or FLAG_BARRIER[m] then
            return false
        end

        -- Jcc / SETcc / CMOVcc read flags; none of them writes flags.
        local readsOnly = (m:sub(1, 1) == 'j' and ccOf(m) ~= nil)
            or m:match('^set') or m:match('^cmov')

        if not readsOnly then
            local f, u, known = flagSets(rec)
            for j = 1, #need do
                local k = need[j]
                if (f and f[k]) or (u and u[k]) then return false end
            end
            if not known and not m:match('^cvt') then return false end
        end
    end
    return true
end

local IMPLICIT_AX_DX = set{'mul', 'imul', 'div', 'idiv'}

local function famLive(w, s, e, f)
    for i = s + 1, e - 1 do
        local m = w[i].mnem
		if m == 'ret' or m == 'retn' or m == 'retf' or FLAG_BARRIER[m] then
            return false
        end
        local readsFlagsOnly = (m:sub(1, 1) == 'j' and ccOf(m) ~= nil)

        if readsFlagsOnly then
            -- Jcc writes nothing: transparent.
        elseif m == 'call' or m == 'jmp' then
            if VOLATILE[f] then return false end
        elseif IMPLICIT_AX_DX[m] then
            if f == 'a' or f == 'd' then return false end
        elseif DESTW[m] then
            local o = recOps(w[i])
            if fam(o[1]) == f then return false end
            if TWO_DEST[m] and fam(o[2]) == f then return false end
        elseif TWO_DEST[m] then
            local o = recOps(w[i])
            if fam(o[1]) == f or fam(o[2]) == f then return false end
        elseif m:match('^set') or m:match('^cmov') then
            local o = recOps(w[i])
            if fam(o[1]) == f then return false end
        elseif not NO_WRITE[m] and not NOFLAGS[m] then
            return false
        end
    end
    return true
end

-- Does this instruction leave its destination architecturally undefined?
local function undefDestHere(rec, o)
    local m = rec.mnem
    if m == 'bsf' or m == 'bsr' then
        return true                       -- undefined when source == 0
    end
    if m == 'shld' or m == 'shrd' then
        local k    = immOf(o[#o])
        local bits = operandBits(o[1], rec)
        return (k == nil) or (bits == nil) or (k > bits)
    end
    if m == 'bswap' then
        local r = ri(o[1])
        return (r ~= nil and r.w == 2)    -- 16-bit BSWAP leaves dest undefined
    end
    return false
end

-- Families whose content may be undefined on entry to record i.
local function undefinedFams(w, i)
    -- Kills are only valid inside the segment containing i.
    local segStart = 1
    for j = i - 1, 1, -1 do
        local m = w[j].mnem
        if m == 'call' or m == 'jmp' or m == 'ret' or m == 'retn' or m == 'retf'
        or FLAG_BARRIER[m] or ccOf(m) then
            segStart = j + 1
            break
        end
    end

    local taint = {}
    for j = 1, i - 1 do
        local rec = w[j]
        local m   = rec.mnem
        local o   = recOps(rec)
        local f1  = fam(o[1])

        if undefDestHere(rec, o) then
            if f1 then taint[f1] = true end
        elseif j >= segStart then
            if DESTW[m] and f1 then taint[f1] = nil end
            if TWO_DEST[m] then
                local f2 = fam(o[2])
                if f1 then taint[f1] = nil end
                if f2 then taint[f2] = nil end
            end
            if IMPLICIT_AX_DX[m] and #o == 1 then
                taint['a'] = nil
                taint['d'] = nil
            end
        end
    end
    return taint
end

local HORIZON_NOTE =
    '; HORIZON: writer is the first visible instruction - earlier undefined-dest writes not checked'

local function horizonNote(i)
    if i <= 1 then return HORIZON_NOTE end
    return ''
end

local JCC_LAST, SETCC_LAST, CMOVCC_LAST = {}, {}, {}
for cc in pairs(CC) do
    JCC_LAST['j' .. cc]       = true
    SETCC_LAST['set' .. cc]   = true
    CMOVCC_LAST['cmov' .. cc] = true
end

local function addrText(a)
    local ok, s = pcall(getNameFromAddress, a, true, true, true)
    if ok and type(s) == "string" and s ~= "" then
        return s
    end

    return string_format("%X", a)
end

---------------------------------------------------------------- branch condition resolution

local ALLOW_HISTORICAL_REGISTER_SHORTHAND = true
local HISTORICAL_SHORTHAND_STYLE = "tagged" -- 'tagged' or 'bare'

local CMP_SYM = {
    e = "==",
    z = "==",
    ne = "~=",
    nz = "~=",
    b = "<",
    c = "<",
    nae = "<",
    ae = ">=",
    nb = ">=",
    nc = ">=",
    be = "<=",
    na = "<=",
    a = ">",
    nbe = ">",
    l = "<",
    nge = "<",
    ge = ">=",
    nl = ">=",
    le = "<=",
    ng = "<=",
    g = ">",
    nle = ">"
}

local CMP_SIGNED = set {"l", "nge", "ge", "nl", "le", "ng", "g", "nle"}

local function condVal(o)
    local v = immOf(o)

    if v == 0 then
        return "0"
    end

    local ok, s = pcall(srcExprWidth, o)

    if ok and type(s) == "string" and s ~= "" then
        return s
    end

    return nil
end

---------------------------------------------------------------- bit-mask prose helpers

local function lowestBit(mask)
    if type(mask) ~= "number" or mask <= 0 then
        return nil
    end

    local i = 0

    while mask > 0 and mask % 2 == 0 do
        mask = mask / 2
        i = i + 1
    end

    return i
end

local function highestBit(mask)
    if type(mask) ~= "number" or mask <= 0 then
        return nil
    end

    local i = 0

    while mask >= 2 do
        mask = math.floor(mask / 2)
        i = i + 1
    end

    return i
end

local function bitPositionText(mask)
    if type(mask) ~= 'number' or mask <= 0 then return nil end
    if mask > 0xFFFFFFFF then return nil end

    local ok, bn = pcall(getBits, mask, true)
    if not ok or type(bn) ~= 'table' then return nil end

    local ok2, r = pcall(getOnes, bn)
    if not ok2 or type(r) ~= 'table' or type(r[2]) ~= 'table' then return nil end

    local st = r[2]
    local n = #st
    if n == 0 then return nil end

    local hasRange = false
    for i = 1, n do
        if type(st[i]) == 'string' and string_find(st[i], '-', 1, true) then
            hasRange = true
            break
        end
    end

    -- Two isolated bits are plural too; the old code missed this.
    local plural = (n > 1) or hasRange
    local unit   = plural and 'bits' or 'bit'

    if n == 1 then
        return st[1] .. ' ' .. unit, plural
    end

    if n == 2 then
        return st[1] .. ' and ' .. st[2] .. ' ' .. unit, plural
    end

    local copy = {}
    for i = 1, n do copy[i] = st[i] end
    copy[n] = 'and ' .. copy[n]

    return table.concat(copy, ', ') .. ' ' .. unit, plural
end

local function describeMaskTarget(o, mask)
    local r = ri(o)
    if r then
        local nm = cell(o)
        local lb = lowestBit(mask)
        local hb = highestBit(mask)

        -- Mask could not be located: name the operand's own bytes, not the cell.
        if lb == nil or hb == nil then
            if r.kind == 'int' and r.w < 8 then
                return 'byte range ' .. r.lo .. '..' .. r.hi .. ' of ' .. nm
            end
            return 'register ' .. nm
        end

        local base    = r.lo or 0
        local maxByte = r.hi or 7
        local lo = base + math.floor(lb / 8)
        local hi = base + math.floor(hb / 8)
        if lo > maxByte then lo = maxByte end
        if hi > maxByte then hi = maxByte end

        -- Only a genuinely 64-bit operand covering every byte earns the bare name.
        if r.kind == 'int' and r.w == 8 and lo == 0 and hi == 7 then
            return 'register ' .. nm
        end

        if lo == hi then
            return get_nth(lo + 1) .. ' byte of ' .. nm
        end
        return 'byte range ' .. lo .. '..' .. hi .. ' of ' .. nm
    end

    if isMem(o) then
        local w = memWidth(o)
        local inner = memInner(o) or '?'
        if w == 1 then return 'byte at ' .. inner end
        if w ~= nil then return 'value at ' .. inner end
        return 'memory at ' .. inner
    end

    return 'operand ' .. rawSrc(o)
end

local function maskJumpNote(o, mask, cc)
    if cc ~= "e" and cc ~= "z" and cc ~= "ne" and cc ~= "nz" then
        return nil
    end

    local bits = bitPositionText(mask)
    if bits == nil then
        return nil
    end

    local target = describeMaskTarget(o, mask)
    local relation = (cc == 'e' or cc == 'z') and ' == 0' or ' ~= 0'

    return "If the " .. bits .. " of the " .. target .. relation .. ", then jump"
end

local function cmpJumpNote(a, b, cc)
    if cc == "e" or cc == "z" then
        return "If " .. a .. " equals " .. b .. ", then jump"
    end

    if cc == "ne" or cc == "nz" then
        return "If " .. a .. " does not equal " .. b .. ", then jump"
    end

    if cc == "b" or cc == "c" or cc == "nae" then
        return "If " .. a .. " is unsigned-less-than " .. b .. ", then jump"
    end

    if cc == "ae" or cc == "nb" or cc == "nc" then
        return "If " .. a .. " is unsigned-greater-or-equal " .. b .. ", then jump"
    end

    if cc == "be" or cc == "na" then
        return "If " .. a .. " is unsigned-less-or-equal " .. b .. ", then jump"
    end

    if cc == "a" or cc == "nbe" then
        return "If " .. a .. " is unsigned-greater-than " .. b .. ", then jump"
    end

    if cc == "l" or cc == "nge" then
        return "If " .. a .. " is signed-less-than " .. b .. ", then jump"
    end

    if cc == "ge" or cc == "nl" then
        return "If " .. a .. " is signed-greater-or-equal " .. b .. ", then jump"
    end

    if cc == "le" or cc == "ng" then
        return "If " .. a .. " is signed-less-or-equal " .. b .. ", then jump"
    end

    if cc == "g" or cc == "nle" then
        return "If " .. a .. " is signed-greater-than " .. b .. ", then jump"
    end

    return nil
end

local function operandFamilyIsLive(w, i, e, o)
    local f = fam(o)
    if f == nil then
        return true
    end
    return famLive(w, i, e, f)
end

local function histRef(o, writerAddr, strictExpr, live)
    if live then
        return strictExpr
    end
    return strictExpr .. '@' .. addrText(writerAddr)
end

local FLOAT_CMP_MNEMS =
set {
    "comiss",
    "comisd",
    "ucomiss",
    "ucomisd"
}

local function floatCmpLaneWidth(m)
    -- comisd / ucomisd compare the low quadword (64-bit) [[15]].
    -- comiss / ucomiss compare the low doubleword (32-bit) [[69]].
    return (m:find("sd", 1, true) ~= nil) and 8 or 4
end

local function floatCmpOperand(o, m)
    local r = ri(o)
    if r == nil then
        return nil
    end
    if r.kind ~= "vec" then
        return nil
    end

    local w = floatCmpLaneWidth(m)
    return cell(o) .. "[0.." .. (w - 1) .. "]"
end

local function floatCondFromWriter(w, i, e, cc)
    local rec = w[i]
    local m = rec.mnem

    if not FLOAT_CMP_MNEMS[m] then
        return nil
    end

    local o = recOps(rec)
    if #o ~= 2 then
        return nil
    end

    local a = floatCmpOperand(o[1], m)
    local b = floatCmpOperand(o[2], m)

    if a == nil or b == nil then
        return nil
    end

    local need = CC[cc]
    if need == nil then
        return nil
    end

    -- OF, SF, AF are cleared to 0, so these conditions are constant.
    if cc == 's'  then return 'false', 'SF=0; NEVER taken', false end
    if cc == 'ns' then return 'true',  'SF=0; ALWAYS taken', false end
    if cc == 'o'  then return 'false', 'OF=0; NEVER taken', false end
    if cc == 'no' then return 'true',  'OF=0; ALWAYS taken', false end
    if cc == 'l' or cc == 'nge' then return 'false', 'SF=OF=0; NEVER taken', false end
    if cc == 'ge' or cc == 'nl' then return 'true', 'SF=OF=0; ALWAYS taken', false end
    if cc == 'le' or cc == 'ng' then
        return a .. ' == ' .. b, 'reduces to ZF; equal or unordered', false
    end
    if cc == 'g' or cc == 'nle' then
        return a .. ' ~= ' .. b, 'reduces to not ZF; ordered and unequal', false
    end

    if not flagsLive(w, i, e, need) then
        return nil
    end

    local nanNote = (m:sub(1, 1) == "u") and "quiet NaN" or "signals on QNaN"

    -- If either operand is NaN, CF = ZF = PF = 1 [[12]].
    if cc == "e" or cc == "z" then
        return a .. " == " .. b, "equal or unordered; NaN sets ZF=1; " .. nanNote
    end

    if cc == "ne" or cc == "nz" then
        return a .. " ~= " .. b, "ordered only; NaN sets ZF=1 so jne is NOT taken; " .. nanNote
    end

    if cc == "b" or cc == "c" or cc == "nae" then
        return a .. " < " .. b, "below or unordered; NaN sets CF=1; " .. nanNote
    end

    if cc == "ae" or cc == "nb" or cc == "nc" then
        return a .. " >= " .. b, "ordered only; NaN sets CF=1 so jae is NOT taken; " .. nanNote
    end

    if cc == "be" or cc == "na" then
        return a .. " <= " .. b, "below/equal or unordered; NaN sets CF=ZF=1; " .. nanNote
    end

    if cc == "a" or cc == "nbe" then
        return a .. " > " .. b, "ordered only; NaN sets CF=ZF=1 so ja is NOT taken; " .. nanNote
    end

    if cc == "p" or cc == "pe" then
        return "isnan(" .. a .. ") or isnan(" .. b .. ")", "PF=1 means unordered/NaN; " .. nanNote
    end

    if cc == "np" or cc == "po" then
        return "not (isnan(" .. a .. ") or isnan(" .. b .. "))", "PF=0 means ordered; " .. nanNote
    end

    return nil
end

local function conditionFromWriter(w, i, e, cc)
    local rec = w[i]
    local m = rec.mnem
    local o = recOps(rec)

    ------------------------------------------------------------ float compare

    if FLOAT_CMP_MNEMS[m] then
        return floatCondFromWriter(w, i, e, cc)
    end

    ------------------------------------------------------------ cmp

    if m == "cmp" then
        if #o ~= 2 then
            return nil
        end

        local sym = CMP_SYM[cc]
        if sym == nil then
            return nil
        end

        local aStrict = condVal(o[1])
        local bStrict = condVal(o[2])

        if aStrict == nil or bStrict == nil then
            return nil
        end

        local live1 = operandFamilyIsLive(w, i, e, o[1])
        local live2 = operandFamilyIsLive(w, i, e, o[2])

        local historical = not (live1 and live2)

        if historical and not ALLOW_HISTORICAL_REGISTER_SHORTHAND then
            return nil
        end

        local a = histRef(o[1], rec.a, aStrict, live1)
        local b = histRef(o[2], rec.a, bStrict, live2)

        local note = (cmpJumpNote and cmpJumpNote(aStrict, bStrict, cc)) or (CMP_SIGNED[cc] and "SIGNED" or "UNSIGNED")

        if historical then
            note = note .. "; historical values at " .. addrText(rec.a)
        end

        if isMem(o[1]) or isMem(o[2]) then
            note = note .. "; memory operand not alias-checked"
        end

        return a .. " " .. sym .. " " .. b, note, historical
    end

    ------------------------------------------------------------ test

    if m == "test" then
        if #o ~= 2 then
            return nil
        end

        local aStrict = typedSrcI(o[1])
        if aStrict == nil then
            return nil
        end

        local live1 = operandFamilyIsLive(w, i, e, o[1])

        -- test r, r
        if trim(o[1]):upper() == trim(o[2]):upper() then
            if not live1 and not ALLOW_HISTORICAL_REGISTER_SHORTHAND then return nil end
            local a = histRef(o[1], rec.a, aStrict, live1)
            local historical = not live1
            local note = historical and ('historical value at ' .. addrText(rec.a))
                or 'zero/sign test'
            -- TEST clears OF, so SF~=OF reduces to SF.
            local sgn = '; TEST clears OF, so SF~=OF is just SF'

            if cc == 'e' or cc == 'z' then return a .. ' == 0', note, historical end
            if cc == 'ne' or cc == 'nz' then return a .. ' ~= 0', note, historical end
            if cc == 's'  then return a .. ' < 0',  note, historical end
            if cc == 'ns' then return a .. ' >= 0', note, historical end
            if cc == 'l' or cc == 'nge' then
                return a .. ' < 0', note .. sgn, historical
            end
            if cc == 'ge' or cc == 'nl' then
                return a .. ' >= 0', note .. sgn, historical
            end
            if cc == 'le' or cc == 'ng' then
                return a .. ' <= 0', note .. sgn, historical
            end
            if cc == 'g' or cc == 'nle' then
                return a .. ' > 0', note .. sgn, historical
            end
            return nil
        end

        -- test r, imm mask
        local mask = immOf(o[2])

        if mask == nil or mask == 0 then
            return nil
        end

        if not live1 and not ALLOW_HISTORICAL_REGISTER_SHORTHAND then
            return nil
        end

        local a = histRef(o[1], rec.a, aStrict, live1)
        local historical = not live1

        local maskTxt

        if mask >= 0 then
            maskTxt = string_format("0x%X", mask)
        else
            maskTxt = string_format("-0x%X", -mask)
        end

        local note = (maskJumpNote and maskJumpNote(o[1], mask, cc)) or "bit mask test"

        if historical then
            note = note .. "; historical value at " .. addrText(rec.a)
        end

        if cc == "e" or cc == "z" then
            return "(" .. a .. " & " .. maskTxt .. ") == 0", note, historical
        end

        if cc == "ne" or cc == "nz" then
            return "(" .. a .. " & " .. maskTxt .. ") ~= 0", note, historical
        end

        return nil
    end

    ------------------------------------------------------------ and imm mask

    if m == 'and' and immOf(o[2]) ~= nil and immOf(o[2]) ~= 0 then
        if #o ~= 2 then return nil end
        local mask = immOf(o[2])

        local aStrict = condVal(o[1])
        if aStrict == nil then
            return nil
        end

        local live1 = operandFamilyIsLive(w, i, e, o[1])

        if not live1 and not ALLOW_HISTORICAL_REGISTER_SHORTHAND then
            return nil
        end

        local a = histRef(o[1], rec.a, aStrict, live1)
        local historical = not live1

        local maskTxt

        if mask >= 0 then
            maskTxt = string_format("0x%X", mask)
        else
            maskTxt = string_format("-0x%X", -mask)
        end

        local note = (maskJumpNote and maskJumpNote(o[1], mask, cc)) or "and mask; dst also written"

        if historical then
            note = note .. "; historical dst at " .. addrText(rec.a)
        end

        if cc == "e" or cc == "z" then
            return "(" .. a .. " & " .. maskTxt .. ") == 0", note, historical
        end

        if cc == "ne" or cc == "nz" then
            return "(" .. a .. " & " .. maskTxt .. ") ~= 0", note, historical
        end
    end

    if m == 'and' or m == 'or' or m == 'xor' then
        if #o ~= 2 then return nil end
        if cc ~= 'e' and cc ~= 'z' and cc ~= 'ne' and cc ~= 'nz' then return nil end

        local aS, bS = condVal(o[1]), condVal(o[2])
        if aS == nil or bS == nil then return nil end

        -- AND/OR/XOR read-modify-write o[1]. Its pre-instruction value is
        -- never the current value at a later reader, so always tag it.
        local l1 = false
        local l2 = operandFamilyIsLive(w, i, e, o[2])
        if fam(o[2]) ~= nil and fam(o[2]) == fam(o[1]) then
            l2 = false
        end
        local historical = not (l1 and l2)
        if historical and not ALLOW_HISTORICAL_REGISTER_SHORTHAND then return nil end

        local a = histRef(o[1], rec.a, aS, l1)
        local b = histRef(o[2], rec.a, bS, l2)
        local same = (trim(o[1]):upper() == trim(o[2]):upper())

        local expr
        if m == 'or' then
            expr = same and a or ('(' .. a .. ' | ' .. b .. ')')
        elseif m == 'xor' then
            expr = same and '0' or ('(' .. a .. ' ^ ' .. b .. ')')
        else
            expr = '(' .. a .. ' & ' .. b .. ')'
        end

        local note = 'ZF from the ' .. m:upper() .. ' result; dst also written'
        if historical then
            note = note .. '; historical values at ' .. addrText(rec.a)
        end

        local rel = (cc == 'e' or cc == 'z') and ' == 0' or ' ~= 0'
        return expr .. rel, note, historical
    end

    return nil
end

local function nearestResolvableFlagWriter(w, e, cc)
    local need = CC[cc]
    if need == nil then return nil end
    local crossed = nil

    for i = e - 1, 1, -1 do
        local rec = w[i]
        local m   = rec.mnem

        if m == 'call' or m == 'jmp' or m == 'ret' or m == 'retn' or m == 'retf'
        or FLAG_BARRIER[m] then
            return nil
        end

        -- Jcc / SETcc / CMOVcc read flags; none writes them.
        local readsOnly = (m:sub(1, 1) == 'j' and ccOf(m) ~= nil)
            or m:match('^set') or m:match('^cmov')

        if readsOnly then
            if m:sub(1, 1) == 'j' then crossed = crossed or rec.a end
        else
			local expr, note, historical = conditionFromWriter(w, i, e, cc)
            if expr ~= nil then
                local taint = undefinedFams(w, i)
                local oo    = recOps(rec)
                for j = 1, #oo do
                    local f = fam(oo[j])
                    if f and taint[f] then
                        return nil, nil, nil, nil, m, rec.a,
                            'operand family ' .. f .. ' may be UNDEFINED'
                    end
                end
                if crossed then
                    note = (note or '') ..
                        '; flags survive the not-taken path of ' .. addrText(crossed)
                end
				note = (note or '') .. horizonNote(i)
                return i, expr, note, historical
            end
        end

            -- One call; two distinct abort reasons.
            local f, u, known = flagSets(rec)

            for j = 1, #need do
                local fl = need[j]
                if (f and f[fl]) or (u and u[fl]) then
                    return nil, nil, nil, nil, m, rec.a   -- flag conflict
                end
            end

            if not known then
                return nil, nil, nil, nil, m, rec.a       -- unclassified
            end
        end
    return nil
end

local ARGFAM = {c = 1, d = 2, r8 = 3, r9 = 4}
local ARGNAME = {[1] = "rcx", [2] = "rdx", [3] = "r8", [4] = "r9"}

local function argValue(m, o)
    if o[2] == nil then
        return nil
    end

    if (m == "xor" or m == "sub") and trim(o[1]):upper() == trim(o[2]):upper() then
        return "0"
    end

    if m == "mov" and immOf(o[2]) == 0 then
        return "0"
    end

    if m == "lea" and isMem(o[2]) then
        return memInner(o[2])
    end

    local ok, s = pcall(srcExpr, o[2])
    if ok and type(s) == "string" and s ~= "" then
        return s
    end

    return nil
end

local function callArgs(w, e)
    local seen, out = {}, {}

    for i = e - 1, 1, -1 do
        local r = w[i]
        local m = r.mnem

        -- Basic-block boundary: do not assume values from earlier blocks.
        if m == "call" or m == "jmp" or m == "ret" or ccOf(m) then
            break
        end

        if DESTW[m] then
            local o = recOps(r)
            local slot = ARGFAM[fam(o[1]) or ""]

            if slot and not seen[slot] then
                seen[slot] = true
                out[#out + 1] = {slot = slot, rhs = argValue(m, o)}
            end
        elseif TWO_DEST[m] then
            local o = recOps(r)

            local slot1 = ARGFAM[fam(o[1]) or ""]
            if slot1 and not seen[slot1] then
                seen[slot1] = true
                out[#out + 1] = {slot = slot1, rhs = nil}
            end

            local slot2 = ARGFAM[fam(o[2]) or ""]
            if slot2 and not seen[slot2] then
                seen[slot2] = true
                out[#out + 1] = {slot = slot2, rhs = nil}
            end
        elseif NO_WRITE[m] then
            -- known not to write argument registers
        else
            -- Unknown instruction: it may have written an argument register.
            return nil
        end
    end

    table.sort(
    out,
    function(x, y)
        return x.slot < y.slot
    end
    )
    return out
end

local MAX_EXACT_INT = 2 ^ 53

local function destWidthBytes(o)
    local r = ri(o)
    if r ~= nil then
        return r.w
    end

    if isMem(o) then
        return memWidth(o)
    end

    return nil
end

local function bitPositionTextSafe(mask)
    if type(mask) ~= "number" then
        return nil
    end

    if mask <= 0 then
        return nil
    end

    if mask >= MAX_EXACT_INT then
        return nil
    end

    return bitPositionText(mask)
end

local function describeOperandShort(o)
    local ok, s = pcall(rawSrc, o)
    if ok and type(s) == "string" and s ~= "" then
        return s
    end

    return tostring(o)
end

local function positiveMaskProse(op, mask, targetOperand)
    if type(mask) ~= 'number' or mask < 0 or mask >= MAX_EXACT_INT then
        return nil
    end

    local bits, plural = bitPositionTextSafe(mask)
    if bits == nil then return nil end

    local target = describeMaskTarget(targetOperand, mask)
    local lead   = plural and 'any of the ' or 'the '
    local verb   = plural and 'are' or 'is'

    if op == 'and' then
        return '   // Keeps only the ' .. bits .. ' of the ' .. target .. '; clears others'
    end
    if op == 'or' then
        return '   // Sets the ' .. bits .. ' of the ' .. target .. ' to 1'
    end
    if op == 'xor' then
        return '   // Inverts the ' .. bits .. ' of the ' .. target
    end
    if op == 'test' then
        return '   // Checks whether ' .. lead .. bits .. ' of the ' .. target .. ' ' .. verb .. ' 1'
    end
    return nil
end

local function negativeMaskProse(op, value, targetOperand)
    if type(value) ~= "number" or value >= 0 then
        return nil
    end

    local magnitude = -value

    if magnitude <= 0 or magnitude >= MAX_EXACT_INT then
        return nil
    end

    local widthBytes = destWidthBytes(targetOperand)
    if widthBytes == nil then
        return nil
    end

    local widthBits = widthBytes * 8
    local zeroMask = magnitude - 1
    local target = describeOperandShort(targetOperand)

    local zeroText = nil
    if zeroMask > 0 then
        zeroText = bitPositionTextSafe(zeroMask)
    end

    if op == "or" then
        if zeroText == nil then
            return "   // Sets all " .. widthBits .. " bits of " .. target .. " to 1"
        end

        return "   // Sets all " .. widthBits .. " bits of " .. target .. " except the " .. zeroText .. " to 1"
    end

    if op == "and" then
        if zeroText == nil then
            return "   // Keeps all " .. widthBits .. " bits of " .. target
        end

        return "   // Clears the " .. zeroText .. " of " .. target .. "; keeps all other bits"
    end

    if op == "xor" then
        if zeroText == nil then
            return "   // Inverts all " .. widthBits .. " bits of " .. target
        end

        return "   // Inverts all " .. widthBits .. " bits of " .. target .. " except the " .. zeroText
    end

    if op == "test" then
        if zeroText == nil then
            return "   // Checks whether any bit of " .. target .. " is 1"
        end

        return "   // Checks whether any bit of " .. target .. " other than the " .. zeroText .. " is 1"
    end

    return nil
end

local function maskProse(op, value, targetOperand)
    if value == nil then
        return nil
    end

    if value < 0 then
        return negativeMaskProse(op, value, targetOperand)
    end

    return positiveMaskProse(op, value, targetOperand)
end

local function legacyShiftProse(mnem, count, isImmediate)
    local cnt
    if isImmediate then
        cnt = string_format('%d', count)
    else
        cnt = rawSrc(count)
    end

    if mnem == 'shl' or mnem == 'sal' then
        return '   // Shift bits (position: n -> n+' .. cnt .. ')'
    end
    if mnem == 'shr' then
        return '   // Shift bits (position: n -> n-' .. cnt .. ')'
    end
    if mnem == 'sar' then
        return '   // Shift bits, but preserve sign bit (position: n -> n-' .. cnt .. ')'
    end
    if mnem == 'rol' then
        return '   // Rotate bits (position: n -> n+' .. cnt .. ')'
    end
    if mnem == 'ror' then
        return '   // Rotate bits (position: n -> n-' .. cnt .. ')'
    end
    return nil
end

local function evalAddressExpr(inner)
    local s = trim(inner or "")
    if s == "" then
        return nil
    end
    if s:find("[", 1, true) then
        return nil
    end

    local ok, a = pcall(getAddressSafe, s)

    -- Fallback: strip any 0x prefixes in case an older CE expression
    -- parser rejects them.
    if not ok or a == nil then
        ok, a = pcall(getAddressSafe, s:gsub("0x", ""))
    end

    if not ok or a == nil then
        ok, a = pcall(getAddress, s)
    end

    if ok and type(a) == "number" and a > 0 then
        return string_format("0x%X", a)
    end

    return nil
end

---------------------------------------------------------------- SSE scalar / packed helpers

local function vecReg(o)
    local r = ri(o)
    return r ~= nil and r.kind == "vec"
end

local function packed128Text(o)
    if isMem(o) then
        return "v128[" .. (memInner(o) or "?") .. "]"
    end

    if vecReg(o) then
        return "v128 " .. cell(o)
    end

    return rawSrc(o)
end

local function scalarTy(m)
    local b = m:gsub("^v", "")

    if b:sub(-2) == "ss" then
        return "f32", 4
    end

    if b:sub(-2) == "sd" then
        return "f64", 8
    end

    return nil, nil
end

local function scalarLowRange(width)
    return "[0.." .. (width - 1) .. "]"
end

local function scalarUpperRange(width)
    return "[" .. width .. "..15]"
end

local function scalarOperandText(o, ty, width)
    if isMem(o) then return ty .. "[" .. (memInner(o) or "?") .. "]" end
    if vecReg(o) then return ty .. ' ' .. cell(o) .. scalarLowRange(width) end
    return rawSrc(o)
end

local function scalarDstLow(o, ty, width)
    if vecReg(o) then return ty .. ' ' .. cell(o) .. scalarLowRange(width) end
    return rawSrc(o)
end

local function pow2Int(k)
    if type(k) ~= "number" or k < 0 or k > 62 then
        return nil
    end

    local v = 1

    for _ = 1, k do
        v = v * 2
    end

    return v
end

local function pow2Text(k)
    local v = pow2Int(k)

    if v ~= nil then
        return tostring(v)
    end

    return "2^" .. tostring(k)
end

local function readLaneMask(o, byteCount)
    local inner = memInnerRaw(o)
    if inner == nil then return nil end
    local hex = inner:match('^%s*(%x+)%s*$')
    if hex == nil then return nil end
    local a = tonumber(hex, 16)
    if a == nil then return nil end
    local ok, t = pcall(readBytes, a, byteCount, true)
    if ok and type(t) == 'table' and #t == byteCount then return t end
    return nil
end

local function signMaskTags(m, tbl, step)
    local base   = m:gsub('^v', '')
    local isXor  = (base=='xorps' or base=='xorpd' or base=='pxor')
    local isAnd  = (base=='andps' or base=='andpd' or base=='pand')
    local isAndn = (base=='andnps' or base=='andnpd' or base=='pandn')
    if not (isXor or isAnd or isAndn) then return nil end

    local tags, any = {}, false
    for lane = 0, (#tbl / step) - 1 do
        local off = lane * step
        local lowZero, lowFF, allZero, allFF = true, true, true, true
        for b = 1, step - 1 do
            local v = tbl[off + b]
            if v ~= 0x00 then lowZero = false; allZero = false end
            if v ~= 0xFF then lowFF   = false; allFF   = false end
        end
        local msb = tbl[off + step]
        if msb ~= 0x00 then allZero = false end
        if msb ~= 0xFF then allFF   = false end

        local signBit = (lowZero and msb == 0x80)
        local absMask = (lowFF   and msb == 0x7F)
        local tag
        if isXor then
            if signBit then tag='Negate'; any=true
        elseif allZero then tag='Keep'
    elseif allFF then tag='Invert' end
elseif isAnd then
    if absMask then tag='Abs'; any=true
elseif signBit then tag='SignBit'; any=true
elseif allFF then tag='Keep'
elseif allZero then tag='Zero' end
else
    if absMask then tag='Abs(~src1)'; any=true
elseif signBit then tag='SignBit(~src1)'; any=true
elseif allZero then tag='Zero' end
end
if tag == nil then return nil end
tags[lane + 1] = tag
end
if not any then return nil end
return tags
end

-- ============================================================
-- TEMPLATES — phases 1-2, culled and strict.
--
-- ADMISSION RULE: an n=1 entry must state something the bytes do not —
-- hidden state, a different operation, a convention, or a decoded immediate.
-- Pure restatements are gone. There is NO opaque fallback: an unmatched
-- instruction gets no note, which is correct for a human reader.
-- ============================================================

local function mk(id, n, lasts, match, emit, guard, pri)
    return {
        id = id,
        n = n,
        last = lasts,
        match = match,
        emit = emit,
        guard = guard,
        pri = pri or 0
    }
end

local TEMPLATES = {}

local function add(t)
    TEMPLATES[#TEMPLATES + 1] = t
end

local function isPow2(n)
    if type(n) ~= "number" or n < 1 then
        return false
    end
    while n > 1 do
        if n % 2 ~= 0 then
            return false
        end
        n = n / 2
    end
    return n == 1
end

local LOCKOPS =
set {
    "add",
    "sub",
    "and",
    "or",
    "xor",
    "adc",
    "sbb",
    "inc",
    "dec",
    "neg",
    "not",
    "xadd",
    "btc",
    "btr",
    "bts",
    "cmpxchg"
}

add(mk('float_sign_mask', 1, set{
    'xorps','xorpd','pxor','andps','andpd','pand',
    'andnps','andnpd','pandn',
    'vxorps','vxorpd','vpxor','vandps','vandpd','vpand',
    'vandnps','vandnpd','vpandn'
}, function(w, s, e)
    local o = recOps(w[e])
    local m = w[e].mnem
    local d, a, b
    if m:sub(1,1) == 'v' then
        if #o ~= 3 then return nil end
        d, a, b = o[1], o[2], o[3]
    else
        if #o ~= 2 then return nil end
        d, a, b = o[1], o[1], o[2]
    end
    if not isMem(b) then return nil end
    local rd = ri(d)
    if rd == nil or rd.kind ~= 'vec' or rd.w > 32 then return nil end
    local step = (m:find('pd', 1, true) and not m:find('pand', 1, true)) and 8 or 4
    local tbl  = readLaneMask(b, rd.w)
    if tbl == nil then return nil end
    local tags = signMaskTags(m, tbl, step)
    if tags == nil then return nil end
    return {d = d, a = a, tags = tags, step = step, m = m}
end,
function(w, s, e, c)
    local first, same = c.tags[1], true
    for i = 2, #c.tags do
        if c.tags[i] ~= first then same = false break end
    end
    local ty = (c.step == 8) and 'doubles' or 'floats'
    local A  = cell(c.a)
    local caveat = '   // mask READ from memory at annotation time — may be stale'

    if same then
        if first == 'Negate' then
            return dstExpr(c.d) .. ' = -' .. A .. '   // Negate all ' .. ty .. caveat
        elseif first == 'Abs' then
            return dstExpr(c.d) .. ' = abs(' .. A .. ')   // Abs of all ' .. ty .. caveat
        elseif first == 'SignBit' then
            return dstExpr(c.d) .. ' = signbit(' .. A .. ')   // isolate sign lanes' .. caveat
        end
    end

    local parts = {}
    for i = 1, #c.tags do
        local idx, t = i - 1, c.tags[i]
        if t == 'Negate' then parts[#parts+1] = cell(c.d)..'['..idx..'] = -'..A..'['..idx..']'
    elseif t == 'Abs' then parts[#parts+1] = cell(c.d)..'['..idx..'] = abs('..A..'['..idx..'])'
elseif t == 'Zero' then parts[#parts+1] = cell(c.d)..'['..idx..'] = 0'
elseif t == 'Keep' then parts[#parts+1] = cell(c.d)..'['..idx..'] = '..A..'['..idx..']'
else parts[#parts+1] = cell(c.d)..'['..idx..'] = '..t end
end
return table.concat(parts, '; ') .. caveat
end, nil, 2))

-- Binary and unary scalar ops kept separate: sqrt takes one source.
local SCALAR_BIN = {
    addss = '+', subss = '-', mulss = '*', divss = '/',
    addsd = '+', subsd = '-', mulsd = '*', divsd = '/'
}
local SCALAR_UN = {
    sqrtss = 'sqrt', sqrtsd = 'sqrt'
}

local SCALAR_ARITH_LAST = {}
do
    local function reg(base)
        SCALAR_ARITH_LAST[base]        = true
        SCALAR_ARITH_LAST['v' .. base] = true
    end
    for base in pairs(SCALAR_BIN) do reg(base) end
    for base in pairs(SCALAR_UN)  do reg(base) end
end

add(mk('scalar_arith', 1, SCALAR_ARITH_LAST, function(w, s, e)
    local o    = recOps(w[e])
    local m    = w[e].mnem
    local base = m:gsub('^v', '')
    local op   = SCALAR_BIN[base]
    local un   = SCALAR_UN[base]
    if op == nil and un == nil then return nil end

    local ty, width = scalarTy(m)
    if ty == nil then return nil end

    local rd = ri(o[1])
    if rd == nil or rd.kind ~= 'vec' then return nil end
    -- ss/sd are LIG: VEX.L=1 is unpredictable. Refuse ymm/zmm destinations.
    if rd.w ~= 16 then return nil end

    local isVex = (m:sub(1, 1) == 'v')

    if #o == 2 then
        if isVex then return nil end
        if not (vecReg(o[2]) or isMem(o[2])) then return nil end
        return {o = o, m = m, ty = ty, width = width,
        op = op, un = un, form = 'legacy'}

    elseif #o == 3 then
        if not isVex then return nil end
        if not vecReg(o[2]) then return nil end
        if not (vecReg(o[3]) or isMem(o[3])) then return nil end
        return {o = o, m = m, ty = ty, width = width,
        op = op, un = un, form = 'vex'}
    end

    return nil
end,
function(w, s, e, c)
    local d, a, b
    if c.form == 'legacy' then
        d, a, b = c.o[1], c.o[1], c.o[2]
    else
        d, a, b = c.o[1], c.o[2], c.o[3]
    end

    local dLow = scalarDstLow(d, c.ty, c.width)
    local aLow = scalarDstLow(a, c.ty, c.width)
    local bTxt = scalarOperandText(b, c.ty, c.width)

    local expr
    if c.un ~= nil then
        expr = c.un .. '(' .. bTxt .. ')'
    else
        expr = aLow .. ' ' .. c.op .. ' ' .. bTxt
    end

    local hi = scalarUpperRange(c.width)

    if c.form == 'legacy' then
        return dLow .. ' = ' .. expr .. '; ' .. cell(d) .. hi .. ' preserved' ..
            '   // scalar ' .. c.ty .. '; only the low lane is computed' ..
            '; all bits above ' .. (c.width * 8) .. ' UNCHANGED (legacy SSE)'
    end

    return dLow .. ' = ' .. expr .. '; ' .. cell(d) .. hi .. ' = ' .. cell(a) .. hi ..
        '   // VEX scalar ' .. c.ty .. '; bits ' .. (c.width * 8) .. '..127 copied from ' ..
        cell(a) .. '; bits above 128 ZEROED (masked EVEX not detected)'
end, nil, 2))

local INVALID64 = set{'das', 'daa', 'aaa', 'aas', 'aad', 'aam', 'into', 'pusha', 'popa', 'bound'}

add(mk('invalid64', 1, INVALID64, function(w, s, e)
    return {m = w[e].mnem}
end,
function(w, s, e, c)
    return c.m .. '   // INVALID in 64-bit mode (#UD) - this byte is DATA, not code'
end, nil, 0))

add(mk('int_imm', 1, set{'int', 'int1'}, function(w, s, e)
    return {m = w[e].mnem, n = immOf(w[e].ops)}
end,
function(w, s, e, c)
    if c.m == 'int1' then return 'int1   // #DB, single-step trap' end
    if c.n == 3 then return 'int3   // breakpoint, #BP' end
    return 'int ' .. (c.n and string_format('0x%02X', c.n) or '?') ..
    '   // software interrupt, vector ' .. (c.n and tostring(c.n) or '?') ..
    '; not a Win64 call mechanism'
end, nil, 1))

---------------------------------------------------------------- A: ABI / purpose

add(mk('abi_frame_lea', 1, set{'lea'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    if trim(o[1]):lower() ~= 'rsp' then return nil end
    local inner = memInnerRaw(o[2])
    if inner == nil then return nil end
    local sign, hex = inner:lower():match('^%s*rsp%s*([%+%-])%s*(%x+)%s*$')
    if sign == nil then return nil end
    local v = tonumber(hex, 16)
    if v == nil then return nil end
    return {v = v, sub = (sign == '-')}
end,
function(w, s, e, c)
    local note
    if c.v == 0x20 then note = 'Win64 shadow space (4 x 8 bytes)'
elseif c.v == 0x28 then note = 'Win64 shadow space + 8-byte alignment'
else note = 'stack frame adjust; locals/padding, purpose not proven' end
if not c.sub then note = note .. ' (release)' end
return string_format('rsp = rsp %s 0x%X', c.sub and '-' or '+', c.v) ..
'   // ' .. note .. '; LEA form, no flags, no memory read'
end, nil, 0))

add(
mk(
"abi_push_rbp",
2,
set {"mov"},
function(w, s, e)
    if w[s].mnem ~= "push" or trim(w[s].ops):lower() ~= "rbp" then
        return nil
    end
    if tgtText(w[e].ops):gsub("%s", ""):lower() ~= "rbp,rsp" then
        return nil
    end
    return {}
end,
function()
    return "[ABI] frame prologue"
end,
nil,
1
)
)

add(
mk(
"abi_frame",
1,
set {"sub", "add"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 or trim(o[1]):lower() ~= "rsp" then
        return nil
    end
    local v = immOf(o[2])
    if v == nil then
        return nil
    end
    return {v = v, op = w[e].mnem}
end,
function(w, s, e, c)
    local op, v = c.op, c.v

    -- add rsp,-8 is rsp = rsp - 8; fold the sign into the operator.
    if v < 0 then
        op = (op == 'sub') and 'add' or 'sub'
        v = -v
    end

    local note
    if v == 0x20 then
        note = (op == 'sub')
        and 'Win64 shadow space (4 x 8 bytes)'
        or 'teardown of Win64 shadow space'
    elseif v == 0x28 then
        note = (op == 'sub')
        and 'Win64 shadow space + 8-byte alignment'
        or 'teardown of Win64 shadow space + alignment'
    else
        note = 'stack frame adjust; locals/padding, purpose not proven'
    end

    return dstExpr('rsp') .. ' = rsp ' .. ((op == 'sub') and '-' or '+') ..
    string_format(' 0x%X', v) .. '   // ' .. note
end, nil, 1))

add(
mk(
"abi_cookie",
1,
set {"mov"},
function(w, s, e)
    if not tgtText(w[e].ops):lower():find("gs:[", 1, true) then
        return nil
    end
    return {}
end,
function()
    return "[ABI] gs-segment read   // TEB field; purpose depends on offset"
end,
nil,
1
)
)

add(
mk(
"abi_secchk",
1,
set {"call", "jmp"},
function(w, s, e)
    local lo = tgtText(w[e].ops):lower()
    if
    not (lo:find("security_check_cookie", 1, true) or lo:find("chkstk", 1, true) or
    lo:find("__guard", 1, true))
    then
        return nil
    end
    return {}
end,
function()
    return "[ABI] security / stack-probe call"
end,
nil,
1
)
)

add(mk('pad', 1, set{'nop', 'int3', 'ud2'}, function(w, s, e)
    return {m = w[e].mnem, ops = trim(w[e].ops), size = w[e].size}
end,
function(w, s, e, c)
    if c.m == 'ud2'  then return 'ud2   // guaranteed #UD' end
    if c.m == 'int3' then return 'int3   // breakpoint, #BP' end
    if c.ops ~= '' then
        return 'nop (' .. c.size .. ' bytes)   // alignment padding; operand form is ' ..
        'decoded but NO memory access occurs; no flags'
    end
    return 'nop   // no architectural effect except rip; no flags'
end, nil, 1))

---------------------------------------------------------------- B: value idioms

add(mk('zero_xor', 1, set{'xor', 'pxor', 'xorps', 'xorpd', 'vpxor', 'vxorps', 'vxorpd'},
function(w, s, e)
    local o = recOps(w[e])
    local n = #o
    if n < 2 then return nil end

    -- All operands must name the same thing.
    local a = trim(o[1]):upper()
    for i = 2, n do
        if trim(o[i]):upper() ~= a then return nil end
    end

    local d    = o[1]
    local r    = ri(d)
    local kind = r and r.kind or (isMem(d) and 'mem' or nil)
    if kind == nil then return nil end

    -- Cell width: the storage actually defined, not the access width.
    local width
    if kind == 'vec' then
        width = 16                       -- these mnemonics define the low 128 bits
    elseif kind == 'int' then
        width = (r.w == 4) and 8 or r.w  -- 32-bit GPR write defines all 64
    else
        width = memWidth(d)
        if width == nil then return nil end
    end

    return {
        d     = d,
        r     = r,
        kind  = kind,
        width = width,
        m     = w[e].mnem,
        vex   = (w[e].mnem:sub(1, 1) == 'v'),
        nops  = n
    }
end,
function(w, s, e, c)
    local lhs
    if c.kind == 'mem' then
        lhs = tyOf(c.width) .. '[' .. (memInner(c.d) or '?') .. ']'
    elseif c.kind == 'vec' then
        lhs = 'v128 ' .. cell(c.d)
    elseif c.r.full then
        lhs = tyOf(c.width) .. ' ' .. cell(c.d)
    else
        lhs = cell(c.d) .. sliceTxt(c.r)
    end

    local parts = {}

    -- Flag effects. Integer XOR/SUB write flags; the SSE/AVX forms do not.
    if FW[c.m] then
        parts[#parts + 1] = 'ZF=1, PF=1; CF=OF=SF=AF=0'
    else
        parts[#parts + 1] = 'no EFLAGS'
    end

    -- What happens to the rest of the storage.
    if c.kind == 'int' then
        if c.r.w == 4 then
            parts[#parts + 1] = 'upper 32 bits of ' .. cell(c.d) .. ' ZEROED'
        elseif not c.r.full then
            parts[#parts + 1] = 'other bytes of ' .. cell(c.d) .. ' UNCHANGED'
        end
    elseif c.kind == 'vec' then
        if c.vex then
            parts[#parts + 1] = 'bits above 128 of ' .. cell(c.d) .. ' ZEROED (VEX)'
        else
            parts[#parts + 1] = 'bits above 128 UNCHANGED (legacy SSE)'
        end
    end

    if c.nops > 3 then
        parts[#parts + 1] = 'EVEX form; mask/zeroing semantics NOT resolved'
    end

    return lhs .. ' = 0   // IDIOM: zeroing; ' .. table.concat(parts, '; ')
end, nil, 2))

add(mk('zero_sub', 1, set{'sub'},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    if trim(o[1]):upper() ~= trim(o[2]):upper() then return nil end

    local d    = o[1]
    local r    = ri(d)
    local kind = r and r.kind or (isMem(d) and 'mem' or nil)
    if kind == nil then return nil end
    if kind == 'vec' then return nil end   -- SUB has no vector form

    local width
    if kind == 'int' then
        width = (r.w == 4) and 8 or r.w
    else
        width = memWidth(d)
        if width == nil then return nil end
    end

    return {d = d, r = r, kind = kind, width = width}
end,
function(w, s, e, c)
    local lhs
    if c.kind == 'mem' then
        lhs = tyOf(c.width) .. '[' .. (memInner(c.d) or '?') .. ']'
    elseif c.r.full then
        lhs = tyOf(c.width) .. ' ' .. cell(c.d)
    else
        lhs = cell(c.d) .. sliceTxt(c.r)
    end

    local parts = {'ZF=1, PF=1; CF=OF=SF=AF=0'}

    if c.kind == 'int' then
        if c.r.w == 4 then
            parts[#parts + 1] = 'upper 32 bits of ' .. cell(c.d) .. ' ZEROED'
        elseif not c.r.full then
            parts[#parts + 1] = 'other bytes of ' .. cell(c.d) .. ' UNCHANGED'
        end
    else
        parts[#parts + 1] = 'memory read-modify-write; not atomic without LOCK'
    end

    return lhs .. ' = 0   // IDIOM: zeroing; ' .. table.concat(parts, '; ')
end, nil, 2))

add(
mk(
"ext_zx",
1,
set {"movzx"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end

    local sw = isMem(o[2]) and memWidth(o[2]) or (ri(o[2]) and ri(o[2]).w)
    if sw == nil then
        return nil
    end

    return {d = o[1], s = o[2], sw = sw}
end,
function(w, s, e, c)
    local src = isMem(c.s) and (tyOf(c.sw) .. "[" .. memInner(c.s) .. "]") or srcExpr(c.s)
    return dstExpr(c.d, true) .. " = zx(" .. src .. ")   // upper bits ZEROED"
end,
nil,
2
)
)

add(mk('ext_sx', 1, set{'movsx', 'movsxd'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local sw
    if isMem(o[2]) then
        sw = memWidth(o[2])
        -- MOVSXD's source is 32-bit by definition, ptr prefix or not.
        if sw == nil and w[e].mnem == 'movsxd' then sw = 4 end
    else
        local rs = ri(o[2])
        sw = rs and rs.w or nil
    end
    if sw == nil then return nil end
    return {d = o[1], s = o[2], sw = sw}
end,
function(w, s, e, c)
    local src
    if isMem(c.s) then
        src = memTyped(c.sw, c.s)
        if src == nil then return nil end
    else
        src = srcExprWidth(c.s)
    end

    local rd    = ri(c.d)
    local narrow = (rd ~= nil and rd.kind == 'int' and rd.w == 4)
    local inner  = (narrow and 'sx32(' or 'sx(') .. src .. ')'

    local note = '   // sign bit REPLICATED'
    if narrow then
        note = note .. ' to 32 bits, then upper 32 bits of ' .. cell(c.d) .. ' ZEROED'
    end

    return dstExpr(c.d) .. ' = ' .. gprWiden(inner, c.d) .. note
end, nil, 2))

add(
mk(
"ext_acc",
1,
set {"cbw", "cwde", "cdqe", "cdq", "cqo", "cwd"},
function(w, s, e)
    return {m = w[e].mnem}
end,
function(w, s, e, c)
    local m = c.m
    if m == "cdq" then
        return "u64 rdx = sx(u32 rax) >> 31   // sign mask for idiv r32"
    end
    if m == "cqo" then
        return "u64 rdx = sx(rax) >> 63     // sign mask for idiv r64"
    end
    if m == "cwd" then
        return "u16 rax[0..1] = sx(rax[0..1]) >> 15   // sign mask for idiv r16"
    end
    if m == "cbw" then
        return "u16 rax[0..1] = sx(rax[0])   // cbw"
    end
    if m == 'cwde' then return 'u64 rax = zx(sx(rax[0..1]))   // cwde' end
    return 'u64 rax = sx(rax[0..3])   // cdqe'
end,
nil,
2
)
)

add(
mk(
"shl_const",
1,
set {"shl", "sal"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end

    local k = immOf(o[2])
    if k == nil or k < 0 then return nil end
    local km = ''
    local masked = maskCount(k, o[1], w[e])
    if masked ~= k then km = '; count masked to 5/6 bits' end
    k = masked
    return {d = o[1], k = k, km = km}

end,
function(w, s, e, c)
    local rhs = srcExprWidth(c.d) .. ' * ' .. pow2Text(c.k)
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
    legacyShiftProse(w[e].mnem, c.k, true) .. truncNote(c.d) .. c.km
end,
nil,
2
)
)

add(
mk(
"shr_const",
1,
set {"shr"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end

    local k = immOf(o[2])
    if k == nil or k < 0 then return nil end
    local km = ''
    local masked = maskCount(k, o[1], w[e])
    if masked ~= k then km = '; count masked to 5/6 bits' end
    k = masked
    return {d = o[1], k = k, km = km}

end,
function(w, s, e, c)
	local rhs = castW(c.d, operandBits(c.d, w[e]), false)
	if rhs == nil then return nil end
	rhs = rhs .. ' / ' .. pow2Text(c.k)
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
    legacyShiftProse(w[e].mnem, c.k, true) .. c.km
end,
nil,
2
)
)

add(
mk(
"sar_const",
1,
set {"sar"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end

    local k = immOf(o[2])
    if k == nil or k < 0 then return nil end
    local km = ''
    local masked = maskCount(k, o[1], w[e])
    if masked ~= k then km = '; count masked to 5/6 bits' end
    k = masked
    return {d = o[1], k = k, km = km}
end,
function(w, s, e, c)
    local rhs = castW(c.d, operandBits(c.d, w[e]), true)
	if rhs == nil then return nil end
	rhs = rhs .. ' / ' .. pow2Text(c.k)
    local rd  = ri(c.d)
    local extra = ''
    if rd ~= nil and rd.kind == 'int' and rd.w == 4 then
        extra = '; zx widens the 32-bit PATTERN, not the signed value'
    end
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
    legacyShiftProse(w[e].mnem, c.k, true) .. extra .. c.km
end,
nil,
2
)
)

add(mk('rot_const', 1, set{'rol', 'ror'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local k = immOf(o[2])
    if k == nil or k < 0 then return nil end

    local bits = operandBits(o[1], w[e])
    if bits == nil then return nil end

    -- Two stages: the 5/6-bit architectural mask, then modulo the
    -- operand width. ROL/ROR only; RCL/RCR go through carry_chain.
    local masked = maskCount(k, o[1], w[e])
    local eff    = masked % bits

    local km = ''
    if masked ~= k then km = km .. '; count masked to 5/6 bits' end
    if eff ~= masked then
        km = km .. '; reduced mod ' .. bits .. ' to ' .. eff
    end

    return {d = o[1], k = eff, raw = k, bits = bits, km = km, m = w[e].mnem}
end,
function(w, s, e, c)
    if c.k == 0 then
        return dstExpr(c.d) .. ' unchanged   // ' .. c.m ..
            ' count ' .. c.raw .. ' reduces to 0; NO flags written' .. c.km
    end

    local rhs = 'rot(' .. srcExprWidth(c.d) .. ', ' ..
        string_format('%d', c.k) .. ')'

    local note = legacyShiftProse(c.m, c.k, true)
    if c.k == 1 then
        note = note .. '; OF written (CF xor new MSB for rol, CF xor bit below MSB for ror)'
    else
        note = note .. '; OF UNDEFINED'
    end
    note = note .. '; SF/ZF/AF/PF UNCHANGED' .. truncNote(c.d) .. c.km

    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) .. note
end, nil, 2))

do
    DESTW['shld'] = true
    DESTW['shrd'] = true
end

add(mk('double_shift', 1, set{'shld', 'shrd'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 3 then return nil end
    local d, src = o[1], o[2]
    if ri(src) == nil then return nil end          -- src is always a register

    local bits = operandBits(d, w[e])
    if bits == nil then return nil end

    local k   = immShiftCount(w[e])
    return {d = d, s = src, bits = bits, k = k, raw = raw,
            left = (w[e].mnem == 'shld'), m = w[e].mnem}
end,
function(w, s, e, c)
    local W, k = c.bits, c.k
    local D    = cell(c.d)

    if k == nil then
        return D .. ' = double-shift(' .. typedSrc(c.d) .. ', ' ..
            typedSrc(c.s) .. ', ' .. rawSrc(c.m and 'cl' or 'cl') .. ')' ..
            '   // ' .. c.m .. '; count in CL, unknown' ..
            '; DEST UNDEFINED if count > ' .. W ..
            '; CF/OF undefined for count > 1; AF undefined for any non-zero count'
    end

    if k == 0 then
        return D .. ' unchanged   // ' .. c.m .. ' count 0 (masked); no flags written'
    end

    if k > W then
        return D .. ' = UNDEFINED   // ' .. c.m .. ' count ' .. k ..
            ' > operand width ' .. W .. '; result AND all six arithmetic flags undefined'
    end

    local A, B = typedSrc(c.d), typedSrc(c.s)
    local uw   = 'u' .. W
    local rhs
    if c.left then
        rhs = '(' .. A .. ' * ' .. pow2Text(k) .. ') | (' ..
            uw .. '(' .. B .. ') / ' .. pow2Text(W - k) .. ')'
    else
        rhs = '(' .. uw .. '(' .. A .. ') / ' .. pow2Text(k) .. ') | (' ..
            B .. ' * ' .. pow2Text(W - k) .. ')'
    end

    local note = '   // ' .. c.m .. ' ' .. (c.left and 'left' or 'right') ..
        ' by ' .. k .. '; low/high ' .. k .. ' bits filled from ' .. typedSrc(c.s) ..
        '; CF = last bit shifted out' ..
        (k == 1 and '; OF written' or '; OF UNDEFINED') ..
        '; AF UNDEFINED'

    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) .. note .. truncNote(c.d)
end, nil, 2))

add(
mk(
"shift_var",
1,
set {"shl", "shr", "sar", "sal"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 or immOf(o[2]) ~= nil then
        return nil
    end

    return {d = o[1], c = o[2], m = w[e].mnem}
end,
function(w, s, e, c)
    local rhs = c.m .. '(' .. srcExprWidth(c.d) .. ', ' .. srcExprWidth(c.c) .. ')'
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
    legacyShiftProse(c.m, c.c, false) ..
    '   // count masked to 5/6 bits; OF UNDEFINED if count>1' .. truncNote(c.d)
end,
nil,
3
)
)

add(
mk(
"rot_var",
1,
set {"rol", "ror"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 or immOf(o[2]) ~= nil then
        return nil
    end

    return {d = o[1], c = o[2], m = w[e].mnem}
end,
function(w, s, e, c)
    local rhs = c.m .. '(' .. srcExprWidth(c.d) .. ', ' .. srcExprWidth(c.c) .. ')'
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
    legacyShiftProse(c.m, c.c, false)
end,
nil,
3
)
)

add(mk('inc_dec', 1, set{'inc', 'dec'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 1 then return nil end
    local d = o[1]

    local width
    local r = ri(d)
    if r ~= nil then
        if r.kind ~= 'int' then return nil end
        width = r.w
    elseif isMem(d) then
        -- ptr prefix first, then the encoding. Both are facts.
        width = memWidth(d) or widthFromBytes(w[e].bytes)
    else
        return nil
    end
    if width == nil then return nil end

    return {d = d, m = w[e].mnem, width = width}
end,
function(w, s, e, c)
    local isM = isMem(c.d)
    local lhs, rhs0

    if isM then
        local inner = memInner(c.d)
        if inner == nil then return nil end
        local t = tyOf(c.width) .. '[' .. inner .. ']'
        lhs, rhs0 = t, t
    else
        lhs  = dstExpr(c.d)
        rhs0 = srcExprWidth(c.d)
    end
    if lhs == nil or rhs0 == nil then return nil end

    local rhs = rhs0 .. (c.m == 'inc' and ' + 1' or ' - 1')

    local note = '   // CF PRESERVED - not a cmp'
    if isM then
        note = note .. '; memory read-modify-write'
    elseif c.width < 8 then
        note = note .. '; truncated to ' .. (c.width * 8) .. ' bits'
    end

    return lhs .. ' = ' .. gprWiden(rhs, c.d) .. note
end, nil, 2))

add(
mk(
"not_neg",
1,
set {"not", "neg"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 1 then
        return nil
    end
    return {d = o[1], m = w[e].mnem}
end,
function(w, s, e, c)
    if c.m == 'not' then
        return dstExpr(c.d) .. ' = ' .. gprWiden('~' .. srcExprWidth(c.d), c.d) ..
        '   // NO flags written'
    end
    return dstExpr(c.d) .. ' = ' .. gprWiden('-' .. srcExprWidth(c.d), c.d) ..
    '   // CF = (src ~= 0)' .. truncNote(c.d)
end,
nil,
2
)
)

add(mk('bit_op', 1, set{'and', 'or', 'xor', 'test'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local dst, src = o[1], o[2]
    local rd, rs = ri(dst), ri(src)
    local width
    if rd ~= nil then width = rd.w
elseif rs ~= nil then width = rs.w
else width = memWidth(dst) or memWidth(src) or widthFromBytes(w[e].bytes) end
if width == nil then return nil end
return {d = dst, s = src, v = immOf(src), m = w[e].mnem, width = width}
end,
function(w, s, e, c)
    local opSym = ({['and']='&', ['or']='|', ['xor']='^', ['test']='&'})[c.m]

    local function operand(o)
        if isMem(o) then return memTyped(c.width, o) end
        local v = immOf(o)
        if v ~= nil then
            if v >= 0 then return string_format('0x%X', v) end
            return string_format('-0x%X', -v)
        end
        return typedSrc(o)
    end

    local A, B = operand(c.d), operand(c.s)
    if A == nil or B == nil then return nil end

    local baseTrans
    if c.m == 'test' then
        baseTrans = 'fl = test(' .. A .. ', ' .. B .. ')'
    else
        local lhs
        if isMem(c.d) then lhs = memTyped(c.width, c.d) else lhs = dstExpr(c.d) end
        if lhs == nil then return nil end
        baseTrans = lhs .. ' = ' .. gprWiden(A .. ' ' .. opSym .. ' ' .. B, c.d)
    end

    local prose = ''
    if c.v then
        if c.v == 0 then
            if c.m == 'and' then prose = '   // Clears all bits'
        elseif c.m == 'or' then prose = '   // No effect; OR with zero'
    elseif c.m == 'xor' then prose = '   // No effect; XOR with zero'
elseif c.m == 'test' then prose = '   // Result is always zero; ZF=1' end
else
    local p = maskProse(c.m, c.v, c.d)
    if p ~= nil then prose = p
elseif c.v < 0 then prose = '   // negative immediate; exact bit mask not resolved'
else prose = '   // immediate mask; exact bit positions not resolved' end
if c.m == 'and' and c.v > 0 and c.v < MAX_EXACT_INT and isPow2(c.v + 1) then
    prose = '   // IDIOM: unsigned modulo ' .. (c.v + 1)
end
end
else
    local sameReg = (trim(c.d):upper() == trim(c.s):upper())
    if c.m == 'test' then
        if sameReg then
            prose = '   // Tests ' .. A .. ' against itself: ZF=1 if zero, ' ..
            'SF=its sign bit, PF=parity of its low byte'
        else
            prose = '   // ZF=1 if (' .. A .. ' & ' .. B .. ') == 0; ' ..
            'no bit position is 1 in both'
        end
    elseif c.m == 'xor' then
        if sameReg then
            prose = '   // IDIOM: Zeroing ' .. A
        else
            prose = '   // Toggles each bit of ' .. A ..
            ' where the corresponding bit of ' .. B .. ' is 1'
        end
    elseif c.m == 'and' then
        prose = '   // Clears each bit of ' .. A ..
        ' where the corresponding bit of ' .. B .. ' is 0; keeps the rest'
    elseif c.m == 'or' then
        prose = '   // Sets each bit of ' .. A ..
        ' to 1 where the corresponding bit of ' .. B .. ' is 1; keeps the rest'
    end
end

if c.m ~= 'test' then prose = prose .. truncNote(c.d) end
return baseTrans .. prose
end, nil, 4))

add(mk('bit_test', 1, set{'bt','bts','btr','btc'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local d, idx = o[1], o[2]
    local bits = operandBits(d, w[e])
    if bits == nil then return nil end
    return {d = d, b = idx, m = w[e].mnem, bits = bits,
            memDest = (ri(d) == nil), imm = immOf(idx)}
end,
function(w, s, e, c)
    local act = ({bt = 'read only', bts = 'then SET',
                  btr = 'then CLEAR', btc = 'then TOGGLE'})[c.m]
    local actProse = ({bt = '', bts = ', then set it to 1',
                       btr = ', then clear it', btc = ', then invert it'})[c.m]

    local D
    if c.memDest then
        D = memTyped(c.bits / 8, c.d)
    else
        D = typedSrc(c.d)
    end
    if D == nil then return nil end

    local I = c.imm ~= nil and rawSrc(c.b) or typedSrc(c.b)
    if I == nil then return nil end

    local base = 'fl.cf = bit(' .. D .. ', ' .. I .. '); ' .. act

    local extra
    if c.imm ~= nil then
        extra = ''
    elseif c.memDest then
        extra = '; memory form: index UNBOUNDED'
    else
        extra = '; index mod ' .. c.bits
    end

    local idx = immOf(c.b)
    if idx ~= nil and idx >= 0 and idx < MAX_EXACT_INT then
        local nth = get_nth(math.floor(idx) + 1)
        return base .. '   // Copy the ' .. nth .. ' bit of ' .. D ..
            ' to CF' .. actProse .. extra .. '; ZF unchanged'
    end
    return base .. '   // Copy bit [' .. I .. '] of ' .. D ..
        ' to CF' .. actProse .. extra .. '; ZF unchanged'
end, nil, 2))

add(
mk(
"bit_scan",
1,
set {"bsf", "bsr", "lzcnt", "tzcnt", "popcnt"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end

    return {d = o[1], s = o[2], m = w[e].mnem}
end,
function(w, s, e, c)
    local f =
    ({
        bsf = "ctz",
        bsr = "bsr",
        lzcnt = "clz",
        tzcnt = "ctz",
        popcnt = "popcount"
    })[c.m]

    local base = dstExpr(c.d, true) .. " = " .. f .. "(" .. rawSrc(c.s) .. ")"

    local note
	local undefDest = '; ' .. rawSrc(c.d) ..
        ' UNDEFINED when source == 0 (Intel); unchanged on AMD'

    if c.m == "bsf" then
        note = 'Store index [0,..] of lowest "1" bit in ' .. rawSrc(c.s) ..
            " into " .. rawSrc(c.d) .. " (ZF=1 if " .. rawSrc(c.s) .. "==0)" .. undefDest
    elseif c.m == "bsr" then
        note = 'Store index [0,..] of highest "1" bit in ' .. rawSrc(c.s) ..
            " into " .. rawSrc(c.d) .. " (ZF=1 if " .. rawSrc(c.s) .. "==0)" .. undefDest
    elseif c.m == "popcnt" then
        note = 'Count "1" bits in ' .. rawSrc(c.s) .. " and store in " .. rawSrc(c.d)
    elseif c.m == "lzcnt" then
        note =
        "Count leading zero bits in " ..
        rawSrc(c.s) .. " and store in " .. rawSrc(c.d) .. " (CF=1 if " .. rawSrc(c.s) .. "==0)"
    elseif c.m == "tzcnt" then
        note =
        "Count trailing zero bits in " ..
        rawSrc(c.s) .. " and store in " .. rawSrc(c.d) .. " (CF=1 if " .. rawSrc(c.s) .. "==0)"
    else
        note = "bit scan/popcount operation"
    end

    return base .. "   // " .. note
end,
nil,
2
)
)

---------------------------------------------------------------- C: arithmetic idioms

add(
mk(
"sdiv_const",
6,
set {"add"},
function(w, s, e)
    local want = {"mov", "imul", "sar", "mov", "shr", "add"}
    for i = 0, 5 do
        if w[s + i].mnem ~= want[i + 1] then
            return nil
        end
    end

    local o0 = recOps(w[s])
    local o1 = recOps(w[s + 1])
    local o2 = splitOps(w[s + 2].ops)
    local o3 = splitOps(w[s + 3].ops)
    local o4 = splitOps(w[s + 4].ops)
    local o5 = splitOps(w[s + 5].ops)

    if #o0 ~= 2 or #o2 ~= 2 or #o3 ~= 2 or #o4 ~= 2 or #o5 ~= 2 then
        return nil
    end

    local magicDest = trim(o0[1]):lower()
    if magicDest ~= "rax" and magicDest ~= "eax" then
        return nil
    end

    local magic = immOf(o0[2])
    local k = immOf(o2[2])
    if magic == nil or k == nil then
        return nil
    end

    local src
    if #o1 == 1 then
        src = o1[1]
    elseif #o1 == 2 then
        if trim(o1[1]):lower() ~= magicDest then
            return nil
        end
        src = o1[2]
    else
        return nil
    end

    local function eq(a, b)
        return trim(a):lower() == b
    end

    if not eq(o2[1], "rdx") then
        return nil
    end
    if not (eq(o3[1], "rax") and eq(o3[2], "rdx")) then
        return nil
    end
    if not (eq(o4[1], "rax") and immOf(o4[2]) == 63) then
        return nil
    end
    if not (eq(o5[1], "rax") and eq(o5[2], "rdx")) then
        return nil
    end

    return {magic = magic, k = k, src = src, d = o0[1], bits = ri(o0[1]).w * 8}
end,
function(w, s, e, c)
    local rhs = 'i' .. c.bits .. '(' .. srcExprWidth(c.src) .. ') / D'
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
        string_format('   // MAGIC=0x%X K=%d: recover D from (MAGIC,K)', c.magic, c.k) ..
        '; SIGNED'
end,
nil,
1
)
)

add(
mk(
"smod_pow2",
6,
set {"sub"},
function(w, s, e)
    local want = {"mov", "cdq", "and", "add", "and", "sub"}
    for i = 0, 5 do
        if w[s + i].mnem ~= want[i + 1] then
            return nil
        end
    end

    local o0 = recOps(w[s])
    local o2 = splitOps(w[s + 2].ops)
    local o3 = splitOps(w[s + 3].ops)
    local o4 = splitOps(w[s + 4].ops)
    local o5 = splitOps(w[s + 5].ops)

    if #o0 ~= 2 or #o2 ~= 2 or #o3 ~= 2 or #o4 ~= 2 or #o5 ~= 2 then
        return nil
    end

    local k1 = immOf(o2[2])
    local k2 = immOf(o4[2])
    if k1 == nil or k1 ~= k2 or k1 < 1 then
        return nil
    end

    local function eq(a, b)
        return trim(a):lower() == b
    end

    if
    not (eq(o0[1], "eax") and eq(o3[1], "eax") and eq(o3[2], "edx") and eq(o5[1], "eax") and
    eq(o5[2], "edx"))
    then
        return nil
    end

    if not (eq(o2[1], "edx") and eq(o4[1], "eax")) then
        return nil
    end

    return {k = k1, src = o0[2]}
end,
function(w, s, e, c)
    return 'u64 rax = zx(i32(' .. srcExprWidth(c.src) .. ') % ' .. (c.k + 1) .. ')' ..
        '   // SIGNED: rounds toward zero, unlike and-mask' ..
        '; upper 32 bits of rax ZEROED'
end,
nil,
1
)
)

add(mk('sdiv_pow2', 5, set{'shr', 'sar'}, function(w, s, e)
    if w[s].mnem   ~= 'mov' then return nil end
    if w[s+1].mnem ~= 'sar' then return nil end
    if w[s+2].mnem ~= 'shr' then return nil end
    if w[s+3].mnem ~= 'add' then return nil end
    local last = w[e].mnem
    if last ~= 'shr' and last ~= 'sar' then return nil end

    local o0, o1 = recOps(w[s]),   recOps(w[s+1])
    local o2, o3 = recOps(w[s+2]), recOps(w[s+3])
    local o4 = recOps(w[e])
    if #o0 ~= 2 or #o1 ~= 2 or #o2 ~= 2 or #o3 ~= 2 or #o4 ~= 2 then return nil end

    local d = trim(o0[1]):upper()
    if trim(o1[1]):upper() ~= d then return nil end
    if trim(o2[1]):upper() ~= d then return nil end
    if trim(o3[1]):upper() ~= d then return nil end
    if trim(o4[1]):upper() ~= d then return nil end

    local src = trim(o0[2])
    if isMem(src) then return nil end
    if trim(o3[2]):upper() ~= src:upper() then return nil end
    if fam(o0[1]) == fam(src) then return nil end

    local r = ri(o0[1])
    if r == nil or r.kind ~= 'int' then return nil end
    local bits = r.w * 8

    local k1, k2, k3 = immOf(o1[2]), immOf(o2[2]), immOf(o4[2])
    if k1 == nil or k2 == nil or k3 == nil then return nil end
    if k3 < 1 or k3 > bits - 1 then return nil end
    if k2 ~= bits - k3 then return nil end
    -- two accepted sign-extraction shapes
    if k1 ~= k3 - 1 and k1 ~= bits - 1 then return nil end

    return {d = o0[1], src = src, k = k3, bits = bits, logical = (last == 'shr')}
end,
function(w, s, e, c)
    local dv  = pow2Int(c.k)
    local txt = dv and tostring(dv) or ('2^' .. c.k)
    local rhs = 'i' .. c.bits .. '(' .. srcExprWidth(c.src) .. ') / ' .. txt

    local note = 'SIGNED divide by ' .. txt .. '; bias ' ..
        (dv and (dv - 1) or '?') .. ' added when negative (rounds toward zero)'
    if c.logical then
        note = note .. '; final shift LOGICAL - low ' .. (c.bits - c.k) ..
            ' bits agree with a true signed divide, high bits do not'
    end

    local r = ri(c.d)
    if r ~= nil and r.kind == 'int' and r.w == 4 then
        note = note .. '; upper 32 bits of ' .. cell(c.d) .. ' ZEROED'
    elseif r ~= nil and r.kind == 'int' and r.w < 8 then
        note = note .. '; other bytes of ' .. cell(c.d) .. ' UNCHANGED'
    end

    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) .. '   // ' .. note
end,
function(w, s, e, c)
    return famLive(w, s, e, fam(c.src))
end, 1))

add(
mk(
"udiv_const",
4,
set {"mov"},
function(w, s, e)
    if w[s].mnem ~= "mov" or w[s + 1].mnem ~= "mul" or w[s + 2].mnem ~= "shr" or w[s + 3].mnem ~= "mov" then
        return nil
    end

    local o0 = recOps(w[s])
    local o1 = recOps(w[s + 1])
    local o2 = splitOps(w[s + 2].ops)
    local o3 = splitOps(w[s + 3].ops)

    if #o0 ~= 2 or #o1 ~= 1 or #o2 ~= 2 or #o3 ~= 2 then
        return nil
    end

    local magic = immOf(o0[2])
    local k = immOf(o2[2])
    if magic == nil or k == nil then
        return nil
    end

    local function eq(a, b)
        return trim(a):lower() == b
    end

    if not (eq(o0[1], "rax") or eq(o0[1], "eax")) then
        return nil
    end
    if not eq(o2[1], "rdx") then
        return nil
    end
    if not (eq(o3[1], "rax") and eq(o3[2], "rdx")) then
        return nil
    end

    return {magic = magic, k = k, src = o1[1]}
end,
function(w, s, e, c)
    return string_format("u64 rax = %s / D   // MAGIC=0x%X K=%d", srcExpr(c.src), c.magic, c.k)
end,
nil,
1
)
)

add(mk('widen_mul1', 1, set{'mul', 'imul'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 1 then return nil end
    local src = o[1]
    local rs = ri(src)
    local width
    if rs ~= nil then
        if rs.kind ~= 'int' then return nil end
        width = rs.w
    elseif isMem(src) then
        width = memWidth(src)
    else
        return nil
    end
    if width == nil then return nil end
    return {s = src, width = width, signed = (w[e].mnem == 'imul')}
end,
function(w, s, e, c)
    local W    = c.width
    local sgn  = c.signed
    local cast = sgn and 'sx' or 'zx'
    local kind = sgn and 'SIGNED' or 'UNSIGNED'
    local tail = '; CF/OF set if upper half nonzero; SF/ZF/PF/AF UNDEFINED'

    local B = isMem(c.s) and memTyped(W, c.s) or srcExprWidth(c.s)
    if B == nil then return nil end

    if W == 1 then
        return 'rax[0..1] = ' .. cast .. '(rax[0]) * ' .. cast .. '(' .. B .. ')' ..
        '   // ' .. kind .. ' 8x8->16 into AX; other bytes of rax UNCHANGED' .. tail
    end

    if W == 2 then
        local tt = sgn and 'i32' or 'u32'
        return tt .. ' t = ' .. cast .. '(rax[0..1]) * ' .. cast .. '(' .. B .. ')' ..
        '; rax[0..1] = t[0..1]; rdx[0..1] = t[2..3]' ..
        '   // ' .. kind .. ' 16x16->32 into DX:AX; other bytes UNCHANGED' .. tail
    end

    if W == 4 then
        local tt = sgn and 'i64' or 'u64'
        -- Write-back is ALWAYS zx: a 32-bit register write zero-extends
        -- regardless of the multiply's signedness.
        return tt .. ' t = ' .. cast .. '(rax[0..3]) * ' .. cast .. '(' .. B .. ')' ..
        '; u64 rax = zx(t[0..3]); u64 rdx = zx(t[4..7])' ..
        '   // ' .. kind .. ' 32x32->64 into EDX:EAX; both halves zero-extend' .. tail
    end

    if W == 8 then
        local tt = sgn and 'i128' or 'u128'
        local A  = sgn and 'sx(rax)' or 'rax'
        local BB = sgn and ('sx(' .. B .. ')') or B
        return tt .. ' t = ' .. A .. ' * ' .. BB ..
        '; rax = t[0..7]; rdx = t[8..15]' ..
        '   // ' .. kind .. ' 64x64->128 into RDX:RAX' .. tail
    end

    return nil
end, nil, 3))

add(
mk(
"widen_mul",
2,
set {"imul", "mul"},
function(w, s, e)
    if w[s].mnem ~= "mov" then
        return nil
    end

    local o1 = recOps(w[e])
    local o0 = recOps(w[s])

    if #o1 ~= 1 or #o0 ~= 2 then
        return nil
    end

    local d0 = trim(o0[1]):lower()
    if d0 ~= "rax" and d0 ~= "eax" then
        return nil
    end

    local r = ri(o1[1])
    if r == nil then
        return nil
    end

    return {src = o1[1], m = w[e].mnem, w = r.w}
end,
function(w, s, e, c)
    if c.w == 8 then
        local t = c.m == "imul" and "i128" or "u128"
        return t ..
        " t = rax * " .. rawSrc(c.src) .. "; rax = t[0..7]; rdx = t[8..15]   // 128-bit result in RDX:RAX"
    end

    if c.w == 4 then
        local t = c.m == "imul" and "i64" or "u64"
        return t ..
        " t = u32 rax * " .. rawSrc(c.src) .. "; eax = t[0..3]; edx = t[4..7]   // 64-bit result in EDX:EAX"
    end

    return nil
end,
nil,
1
)
)

add(
mk(
"div_pair",
2,
set {"idiv", "div"},
function(w, s, e)
    local p = w[s].mnem

    if p == "xor" then
        local xo = recOps(w[s])
        if #xo ~= 2 or trim(xo[1]):lower() ~= "edx" or trim(xo[2]):lower() ~= "edx" then
            return nil
        end
    elseif p ~= "cdq" and p ~= "cqo" then
        return nil
    end

    local o = recOps(w[e])
    if #o ~= 1 then
        return nil
    end

    return {src = o[1], m = w[e].mnem}
end,
function(w, s, e, c)
    local sgn = c.m == "idiv"
    local num = sgn and "sx(rax)" or "u128(rdx,rax)"
    local S   = srcExprWidth(c.src)
    local dv
    if sgn then
        dv = 'sx(' .. S .. ')'
    else
        local bits = operandBits(c.src, w[e])
        if bits == nil then return nil end
        dv = 'u' .. bits .. '(' .. S .. ')'
    end
    return "u64 rax, u64 rdx = " .. num .. " / " .. dv .. ", " .. num .. " % " .. dv ..
        "   // quotient->rax, remainder->rdx; TRAPS on /0 or overflow"
end,
nil,
1
)
)

add(
mk(
"imul3",
1,
set {"imul"},
function(w, s, e)
    local o = recOps(w[e])

    if #o == 3 then
        local k = immOf(o[3])
        if k == nil then
            return nil
        end
        return {d = o[1], s = o[2], k = k}
    elseif #o == 2 and immOf(o[2]) ~= nil then
        return {d = o[1], s = o[1], k = immOf(o[2])}
    end

    return nil
end,
function(w, s, e, c)
    local rhs = srcExprWidth(c.s) .. ' * ' .. string_format('0x%X', c.k)
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
    '   // TRUNCATED to operand width; CF/OF set on overflow'
end,
nil,
2
)
)

add(
mk(
"bswap",
1,
set {"bswap"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 1 then
        return nil
    end

    return {d = o[1]}
end,
function(w, s, e, c)
    local r = ri(c.d)
    if r == nil or r.kind ~= 'int' or r.w < 4 then return nil end
    local rhs = 'byteswap' .. (r.w * 8) .. '(' .. srcExprWidth(c.d) .. ')'
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
    '   // Reverse byte order of ' .. srcExprWidth(c.d)
end,
nil,
2
)
)

add(
mk(
"lea_mul",
1,
set {"lea"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end

    local inner = memInner(o[2])
    if inner == nil then
        return nil
    end

    local b, i, sc = inner:match("^%s*([%w]+)%s*%+%s*([%w]+)%*(%d)%s*$")
    if b and b:upper() == i:upper() then
        return {d = o[1], base = b, k = 1 + tonumber(sc)}
    end

    return nil
end,
function(w, s, e, c)
    return dstExpr(c.d, true) ..
    " = " ..
    cell(c.base) ..
    " * " ..
    c.k ..
    "   // IDIOM: lea as multiply; Load value in brackets into first operand; no flags, no memory read"
end,
nil,
1
)
)

add(
mk(
"lea_addr",
1,
set {"lea"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end

    local inner = memInner(o[2])
    if inner == nil then
        return nil
    end

    return {
        d = o[1],
        inner = inner,
        num = evalAddressExpr(inner)
    }
end,
function(w, s, e, c)
    local rhs = c.num or c.inner

    local note

    if c.num then
        note = "= " .. c.inner .. "; address arithmetic; no load, no flags"
    else
        note = "Load value in brackets into first operand; address arithmetic; no load, no flags"
    end

    return dstExpr(c.d, true) .. " = " .. rhs .. "   // " .. note
end,
nil,
2
)
)

add(
mk(
"shl_add",
2,
set {"add", "sub"},
function(w, s, e)
    if w[s].mnem ~= "shl" then
        return nil
    end

    local o0 = recOps(w[s])
    local k = immOf(o0[2])
    if k == nil or k < 1 or k > 3 then
        return nil
    end

    local o1 = recOps(w[e])
    if #o1 ~= 2 then
        return nil
    end
    if trim(o1[1]):upper() ~= trim(o0[1]):upper() then
        return nil
    end

    return {d = o0[1], s = o1[2], k = k, sub = w[e].mnem == "sub"}
end,
function(w, s, e, c)
    local v = pow2Int(c.k)
    if v == nil then return nil end
    v = v + (c.sub and -1 or 1)
    local rhs = srcExprWidth(c.d) .. ' * ' .. tostring(v)
    return dstExpr(c.d) .. ' = ' .. gprWiden(rhs, c.d) ..
    '   // IDIOM: shift+add as multiply' .. truncNote(c.d)
end,
function(w, s, e, c)
    return famLive(w, s, e, fam(c.d))
end,
1
)
)

add(mk('carry_chain', 1, set{'adc', 'sbb', 'rcl', 'rcr'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local d, src = o[1], o[2]
    local rd, rs = ri(d), ri(src)
    local width
    if rd ~= nil then width = rd.w
elseif rs ~= nil then width = rs.w
else width = memWidth(d) or memWidth(src) end
if width == nil then return nil end
return {d = d, s = src, m = w[e].mnem, width = width}
end,
function(w, s, e, c)
    local function operand(o)
        if isMem(o) then return memTyped(c.width, o) end
        return srcExprWidth(o)
    end
    local A, B = operand(c.d), operand(c.s)
    if A == nil or B == nil then return nil end

    local lhs
    if isMem(c.d) then lhs = memTyped(c.width, c.d) else lhs = dstExpr(c.d) end
    if lhs == nil then return nil end

    local op = ({adc = '+', sbb = '-'})[c.m]
    local rhs, note
    if op then
        rhs  = binop(binop(A, op, B), op, 'fl.cf')
        note = '   // CF is an INPUT'
    else
        rhs  = c.m .. '(' .. A .. ', ' .. B .. ', fl.cf)'
        note = '   // rotate THROUGH carry'
    end

    local r = ri(c.d)
    if r ~= nil and r.kind == 'int' and r.w < 8 then
        note = note .. '; truncated to ' .. (r.w * 8) .. ' bits'
    elseif isMem(c.d) then
        note = note .. '; memory read-modify-write'
    end

    return 'fl, ' .. lhs .. ' = ' .. gprWiden(rhs, c.d) .. note
end, nil, 2))

---------------------------------------------------------------- D: control flow

local function cmpJcc(id, writer)
    add(mk(id, 2, JCC_LAST, function(w, s, e)
        if w[s].mnem ~= writer then return nil end
        local cc = ccOf(w[e].mnem)
        if cc == nil then return nil end
        local o = recOps(w[s])
        if #o ~= 2 then return nil end
        if writer == 'test' and trim(o[1]):upper() ~= trim(o[2]):upper() then
            return nil
        end
        return {a = o[1], b = o[2], cc = cc}
    end,
    function(w, s, e, c)
        local target = tgtText(w[e].ops)
        local tail   = horizonNote(s)

        if writer == 'test' then
            local A = typedSrcI(c.a)
            if c.cc == 'e' or c.cc == 'z' then
                return 'if (' .. A .. ' == 0) goto ' .. target ..
                    '   // zero test; signedness irrelevant' .. tail
            end
            if c.cc == 'ne' or c.cc == 'nz' then
                return 'if (' .. A .. ' ~= 0) goto ' .. target ..
                    '   // zero test; signedness irrelevant' .. tail
            end
            if c.cc == 's' then
                return 'if (' .. A .. ' < 0) goto ' .. target ..
                    '   // SIGN bit; signedness IS load-bearing' .. tail
            end
            if c.cc == 'ns' then
                return 'if (' .. A .. ' >= 0) goto ' .. target ..
                    '   // SIGN bit; signedness IS load-bearing' .. tail
            end
            if c.cc == 'l' or c.cc == 'nge' then
                return 'if (' .. A .. ' < 0) goto ' .. target ..
                    '   // SIGN; TEST clears OF' .. tail
            end
            if c.cc == 'ge' or c.cc == 'nl' then
                return 'if (' .. A .. ' >= 0) goto ' .. target ..
                    '   // SIGN; TEST clears OF' .. tail
            end
            if c.cc == 'le' or c.cc == 'ng' then
                return 'if (' .. A .. ' <= 0) goto ' .. target ..
                    '   // signed <= 0; TEST clears OF' .. tail
            end
            if c.cc == 'g' or c.cc == 'nle' then
                return 'if (' .. A .. ' > 0) goto ' .. target ..
                    '   // signed > 0; TEST clears OF' .. tail
            end
            return nil
        end

        -- SF after CMP is the sign of the TRUNCATED difference, which is
        -- not expressible as a binary comparison: that would be JL.
        if c.cc == 's' or c.cc == 'ns' then
            local cond = (c.cc == 's') and 'fl.sf' or 'not fl.sf'
            return 'if (' .. cond .. ') goto ' .. target ..
                '   // SF = sign bit of the truncated difference' ..
                '; NOT signed less-than (that is jl)' .. tail
        end

        local A, B = srcExprWidth(c.a), srcExprWidth(c.b)
        local op   = CCOP[c.cc]
        if op == nil then
            return 'if (' .. CCEXPR[c.cc] .. ') goto ' .. target ..
                '   // no comparison form' .. tail
        end

        if c.cc == 'e' or c.cc == 'z' or c.cc == 'ne' or c.cc == 'nz' then
            return 'if (' .. A .. ' ' .. op .. ' ' .. B .. ') goto ' .. target ..
                '   // equality is bit-exact' .. tail
        end

        local bits = operandBits(c.a, w[s]) or operandBits(c.b, w[s])
        local CA   = castW(c.a, bits, SIGNED[c.cc])
        local CB   = castW(c.b, bits, SIGNED[c.cc])
        if CA == nil or CB == nil then return nil end
        return 'if (' .. CA .. ' ' .. op .. ' ' .. CB .. ') goto ' .. target ..
            '   // ' .. (SIGNED[c.cc] and 'SIGNED' or 'UNSIGNED') .. tail
    end,
    function(w, s, e, c)
        if not flagsLive(w, s, e, CC[c.cc]) then return false end
        local taint = undefinedFams(w, s)
        if taint[fam(c.a)] or taint[fam(c.b)] then return false end
        return true
    end, 1))
end

cmpJcc('cmp_jcc', 'cmp')
cmpJcc('test_jcc', 'test')

add(
mk(
"jcc_alone",
1,
nil,
function(w, s, e)
    local cc = ccOf(w[e].mnem)

    if cc == nil or w[e].mnem:sub(1, 1) ~= "j" then
        return nil
    end

	local srcIdx, expr, note, historical, blkM, blkA, blkWhy =
    nearestResolvableFlagWriter(w, e, cc)

    return {
        cc = cc,
        t = tgtText(w[e].ops),
        expr = expr,
        note = note,
        historical = historical,
        srcIdx = srcIdx,
        blkM = blkM,
        blkA = blkA,
		blkWhy = blkWhy
    }
end,
function(w, s, e, c)
    if c.expr then
        local suffix = "   // " .. (c.note or "resolved from preceding flag writer")

        if c.historical then
            suffix = suffix .. "; not current register values"
        end

        return "if (" .. c.expr .. ") goto " .. c.t .. suffix
    end
    if c.blkM then
        return 'if (' .. CCEXPR[c.cc] .. ') goto ' .. c.t ..
            '   // flags last written by ' .. c.blkM .. ' at ' .. addrText(c.blkA) ..
            '; ' .. (c.blkWhy or 'condition not expressible')
    end
    return "if (" .. CCEXPR[c.cc] .. ") goto " .. c.t .. "   // Flags set earlier; exact source unresolved"
end,
nil,
5
)
)

add(mk('setcc', 1, SETCC_LAST, function(w, s, e)
    local cc = ccOf(w[e].mnem)
    if cc == nil then return nil end
    local o = recOps(w[e])
    if #o ~= 1 then return nil end
    local srcIdx, expr, note, historical, blkM, blkA, blkWhy =
        nearestResolvableFlagWriter(w, e, cc)
    return {d = o[1], cc = cc, expr = expr, note = note,
            historical = historical, srcIdx = srcIdx,
            blkM = blkM, blkA = blkA, blkWhy = blkWhy}
end,
function(w, s, e, c)
    local lhs = dstExpr(c.d)
    if lhs == nil then return nil end

    local suffix = '   // writes ONE BYTE only'
    local rd = ri(c.d)
    if rd ~= nil and rd.kind == 'int' then
        suffix = suffix .. '; other bytes of ' .. cell(c.d) .. ' UNCHANGED'
    elseif isMem(c.d) then
        suffix = suffix .. '; memory byte read-modify-write'
    end

    if c.expr then
        suffix = suffix .. '; flags set at ' .. addrText(w[c.srcIdx].a)
        if c.note then suffix = suffix .. '; ' .. c.note end
        if c.historical then suffix = suffix .. '; historical values, not current' end
    elseif c.blkM then
        suffix = suffix .. '; flags last written by ' .. c.blkM ..
            ' at ' .. addrText(c.blkA) .. '; ' ..
            (c.blkWhy or 'condition not expressible')
    else
        suffix = suffix .. '; flags set earlier, source unresolved'
    end

    local cond = c.expr or CCEXPR[c.cc]
    return lhs .. ' = (' .. cond .. ') ? 1 : 0' .. suffix
end, nil, 3))

add(mk('loop_dec', 2, set{'jnz', 'jne', 'jz', 'je'}, function(w, s, e)
    local m0 = w[s].mnem
    if m0 ~= 'dec' and m0 ~= 'sub' then return nil end
    local o = recOps(w[s])
    if #o < 1 then return nil end
    if m0 == 'sub' and immOf(o[2]) ~= 1 then return nil end
    local cc = ccOf(w[e].mnem)
    if cc == nil then return nil end
    return {d = o[1], cc = cc, t = tgtText(w[e].ops), m = m0}
end,
function(w, s, e, c)
    local cnt = typedSrc(c.d)
    if cnt == nil then return nil end
    local rel = (c.cc == 'ne' or c.cc == 'nz') and '~= 0' or '== 0'
    return 'do { ... } while ((' .. cnt .. ' - 1) ' .. rel .. ')' ..
        '   // counter decremented BEFORE the test' ..
        '; CF preserved by ' .. c.m .. ' 1' .. truncNote(c.d) .. horizonNote(s)
end,
function(w, s, e, c)
    if not flagsLive(w, s, e, CC[c.cc]) then return false end
    local taint = undefinedFams(w, s)
    if taint[fam(c.d)] then return false end
    return true
end, 1))

add(mk('loop_tail', 3, JCC_LAST, function(w, s, e)
    local m0 = w[s].mnem
    if m0 ~= 'inc' and m0 ~= 'add' then return nil end
    if w[s + 1].mnem ~= 'cmp' then return nil end
    local cc = ccOf(w[e].mnem)
    if cc == nil then return nil end

    local o0 = recOps(w[s])
    local o1 = recOps(w[s + 1])
    if #o0 < 1 or #o1 ~= 2 then return nil end

    -- The incremented register MUST be the compared one.
    if trim(o0[1]):upper() ~= trim(o1[1]):upper() then return nil end

    local step = (m0 == 'inc') and 1 or immOf(o0[2])
    return {i = o1[1], n = o1[2], cc = cc, step = step,
            t = tgtText(w[e].ops), srcIdx = s + 1}
end,
function(w, s, e, c)
    local op   = CCOP[c.cc] or '?'
    local bits = operandBits(c.i, w[c.srcIdx]) or operandBits(c.n, w[c.srcIdx])
    local CA   = castW(c.i, bits, SIGNED[c.cc])
    local CB   = castW(c.n, bits, SIGNED[c.cc])
    if CA == nil or CB == nil then return nil end
    local stepTxt = c.step and ('step ' .. c.step) or 'step unknown'
    return 'do { ... } while (' .. CA .. ' ' .. op .. ' ' .. CB .. ')' ..
        '   // post-test loop; ' .. stepTxt .. horizonNote(c.srcIdx)
end,
function(w, s, e, c)
    if not flagsLive(w, s + 1, e, CC[c.cc]) then return false end
    local taint = undefinedFams(w, s + 1)
    if taint[fam(c.i)] or taint[fam(c.n)] then return false end
    return true
end, 1))

add(
mk(
"jump_table",
4,
set {"jmp"},
function(w, s, e)
    if w[s].mnem ~= "cmp" then
        return nil
    end

    local jc = ccOf(w[s + 1].mnem)
    if jc ~= "a" and jc ~= "nbe" and jc ~= "ae" then
        return nil
    end
    if w[s + 2].mnem ~= "movsxd" then
        return nil
    end
    if w[s + 3].mnem ~= "add" then
        return nil
    end

    local o0 = recOps(w[s])
    local bound = immOf(o0[2])
    if bound == nil then
        return nil
    end

    return {idx = o0[1], n = bound + 1, tbl = w[s + 2].ops}
end,
function(w, s, e, c)
    return "switch (" ..
    srcExpr(c.idx) .. ")   // bounds " .. c.n .. "; table location/entry format NOT verified"
end,
nil,
1
)
)

add(
mk(
"vtable_call",
2,
set {"call", "jmp"},
function(w, s, e)
    if w[s].mnem ~= "mov" then
        return nil
    end

    local o0 = recOps(w[s])
    if #o0 ~= 2 or not isMem(o0[2]) then
        return nil
    end

    local inner = memInner(o0[2])
    if inner == nil or inner:find("+", 1, true) then
        return nil
    end

    if not isMem(tgtText(w[e].ops)) then
        return nil
    end

    local d = recOps(w[e])
    local slot = memInner(d[1])
    if slot == nil or not slot:find("+", 1, true) then
        return nil
    end

    local destReg = trim(o0[1]):lower()
    local slotLower = slot:lower()

    if not slotLower:find("%f[%w_]" .. destReg .. "%f[^%w_]") then
        return nil
    end

    return {obj = o0[2], slot = slot}
end,
function(w, s, e, c)
    return srcExpr(c.obj) .. " -> [" .. c.slot .. "](...)   // pointer-chase; vtable is ONE possibility"
end,
nil,
1
)
)

add(
mk(
"call_direct",
1,
set {"call"},
function(w, s, e)
    if isMem(tgtText(w[e].ops)) then
        return nil
    end
    return {t = trim(tgtText(w[e].ops)), args = callArgs(w, e)}
end,
function(w, s, e, c)
    if c.args == nil then
        return c.t .. "(...)   // argument setup unresolved in this window"
    end

    if #c.args == 0 then
        return c.t .. "(...)   // no Win64 argument register written in this block"
    end

    local parts = {}
    for i = 1, #c.args do
        local a = c.args[i]
        parts[#parts + 1] = ARGNAME[a.slot] .. (a.rhs and ("=" .. a.rhs) or "")
    end

    return c.t ..
    "(" ..
    table.concat(parts, ", ") ..
    ")   // " .. #c.args .. " argument register(s) written HERE; others unresolved"
end,
nil,
6
)
)

add(
mk(
"call_indirect",
1,
set {"call", "jmp"},
function(w, s, e)
    if not isMem(tgtText(w[e].ops)) then
        return nil
    end

    local lo = tgtText(w[e].ops):lower()
    local kind = lo:find("__imp_", 1, true) and "IMPORT" or "indirect"

    return {t = trim(tgtText(w[e].ops)), k = kind, m = w[e].mnem}
end,
function(w, s, e, c)
    if c.m == "jmp" then
        return "return " .. c.t .. "(...)   // TAIL CALL if target is outside this function"
        end
        return "[" .. c.t .. "](...)   // " .. c.k .. "; the slot value is the target"
    end,
    nil,
    6
    )
    )

    add(mk('ret', 1, set{'ret', 'retn', 'retf'}, function(w, s, e)
        return {n = immOf(w[e].ops), far = (w[e].mnem == 'retf')}
    end,
    function(w, s, e, c)
        local pop  = c.far and 0x10 or 0x8
        local expr = 'return; u64 rsp = rsp + 0x' .. string_format('%X', pop)
        local note = '   // Win64 CONVENTION: value would be in rax/xmm0; not verified here'
        if c.n ~= nil and c.n > 0 then
            expr = expr .. ' + 0x' .. string_format('%X', c.n)
            note = note .. '; callee also pops 0x' .. string_format('%X', c.n) ..
            ' bytes of arguments'
        end
        if c.far then note = note .. '; FAR return, pops CS:RIP' end
        return expr .. note
    end, nil, 6))

    ---------------------------------------------------------------- E: memory

    add(
    mk(
    "struct_copy",
    2,
    set {"movups", "movdqu", "movaps", "movdqa"},
    function(w, s, e)
        if not isMem(w[s].ops) or not isMem(tgtText(w[e].ops)) then
            return nil
        end

        local o0 = recOps(w[s])
        local o1 = recOps(w[e])

        if #o0 ~= 2 or #o1 ~= 2 then
            return nil
        end
        if not isMem(o0[2]) or not isMem(o1[1]) then
            return nil
        end
        if trim(o0[1]):upper() ~= trim(o1[2]):upper() then
            return nil
        end

        return {src = o0[2], dst = o1[1]}
    end,
    function(w, s, e, c)
        return "16-byte copy " ..
        memInner(c.dst) .. " <- " .. memInner(c.src) .. "   // 4 floats OR one struct: unresolved"
    end,
    nil,
    1
    )
    )

    add(mk('stack_slot', 1, set{'mov'}, function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 2 then return nil end
        local d, src = o[1], o[2]

        local memSide
        if isMem(d) and not isMem(src) then memSide = 1
    elseif isMem(src) and not isMem(d) then memSide = 2
else return nil end

local memOp = (memSide == 1) and d or src
local regOp = (memSide == 1) and src or d

local inner = memInner(memOp)
if inner == nil or not inner:lower():match('^%s*r[sb]p') then return nil end

local rr = ri(regOp)
local width
if rr ~= nil then width = rr.w
else width = memWidth(memOp) or widthFromBytes(w[e].bytes) end
if width == nil then return nil end

return {d = d, s = src, width = width, memSide = memSide}
end,
function(w, s, e, c)
    local memTxt = memTyped(c.width, (c.memSide == 1) and c.d or c.s)
    if memTxt == nil then return nil end

    local lhs, rhs
    if c.memSide == 1 then
        local regOp = c.s
        rhs = typedSrc(regOp)
        lhs = memTxt
    else
        lhs, rhs = dstExpr(c.d), memTxt
    end
    if lhs == nil or rhs == nil then return nil end

    local dir = (c.memSide == 1) and 'store' or 'load'
    return lhs .. ' = ' .. gprWiden(rhs, c.d) ..
    '   // stack slot ' .. dir .. ': home space, register spill, OR a local' ..
    ' - one offset, several roles'
end, nil, 7))

---------------------------------------------------------------- F: SSE / AVX

add(
mk(
"fabs_sse",
3,
set {"andps", "andpd", "pand", "vandps"},
function(w, s, e)
    if w[s].mnem ~= "pcmpeqd" then
        return nil
    end
    if w[s + 1].mnem ~= "psrld" then
        return nil
    end

    local o1 = recOps(w[s + 1])
    if immOf(o1[2]) ~= 1 then
        return nil
    end

    local o0 = recOps(w[s])
    if #o0 ~= 2 or trim(o0[1]):upper() ~= trim(o0[2]):upper() then
        return nil
    end

    local o2 = recOps(w[e])
    if #o2 ~= 2 then
        return nil
    end
    if trim(o2[2]):upper() ~= trim(o0[1]):upper() then
        return nil
    end

    return {d = o2[1], mask = o0[1]}
end,
function(w, s, e, c)
    return dstExpr(c.d, true) .. " = abs(f32 " .. cell(c.d) .. ")   // 0x7FFFFFFF per 32-bit lane; NOT f64"
end,
function(w, s, e, c)
    return famLive(w, s + 2, e, fam(c.mask))
end,
1
)
)

add(
mk(
"scalar_ss",
1,
set {"movss", "movsd"},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end
    if isMem(o[1]) and isMem(o[2]) then
        return nil
    end

    local mem = isMem(o[1]) or isMem(o[2])
    local lw = w[e].mnem == "movss" and 4 or 8

    return {o = o, mem = mem, lw = lw}
end,
function(w, s, e, c)
    local ty = c.lw == 4 and "f32" or "f64"
    local d, src = c.o[1], c.o[2]

    -- store: memory <- low lane of register
    if isMem(d) then
        return ty ..
        "[" ..
        memInner(d) ..
        "] = " ..
        scalarSrc(src, c.lw) ..
        "   // store: low " ..
        c.lw ..
        " bytes of source register written to memory;" ..
        " source register unchanged; no flags"
    end

    -- load: register <- memory (upper lanes cleared, legacy SSE)
    if c.mem then
        return cell(d) .. '[0..' .. (c.lw - 1) .. '] = ' .. ty .. '[' .. memInner(src) .. ']' ..
        '   // upper lanes CLEARED; no flags'
    end

    -- register to register: low lane copied, upper lanes preserved
    return cell(d) ..
    "[0.." ..
    (c.lw - 1) ..
    "] = " ..
    scalarSrc(src, c.lw) ..
    "   // upper lanes PRESERVED — reg-reg form differs from reg-mem; no flags"
end,
nil,
3
)
)

local PACKED_OP_BASE = {
    addps = "+",
    addpd = "+",
    subps = "-",
    subpd = "-",
    mulps = "*",
    mulpd = "*",
    divps = "/",
    divpd = "/",
    minps = "min",
    maxps = "max",
    minpd = "min",
    maxpd = "max",
    andps = "&",
    orps = "|",
    xorps = "^",
    andpd = "&",
    orpd = "|",
    xorpd = "^",
    paddb = "+",
    paddw = "+",
    paddd = "+",
    paddq = "+",
    psubb = "-",
    psubw = "-",
    psubd = "-",
    psubq = "-",
    pxor = "^",
    por = "|",
    pand = "&"
}

local PACKED_ARITH_LAST = {}

for base in pairs(PACKED_OP_BASE) do
    PACKED_ARITH_LAST[base] = true
    PACKED_ARITH_LAST["v" .. base] = true
end

local function packedLaneDesc(m)
    local b = m:gsub("^v", "")

    if b == "pand" or b == "por" or b == "pxor" then
        return "integer bitwise", 1
    end

    if b:match("ps$") then
        return "f32", 4
    end
    if b:match("pd$") then
        return "f64", 2
    end
    if b:match("b$") then
        return "i8", 16
    end
    if b:match("w$") then
        return "i16", 8
    end
    if b:match("d$") then
        return "i32", 4
    end
    if b:match("q$") then
        return "i64", 2
    end

    return "?", 0
end

-- Define these helpers BEFORE the templates section if they aren't already:
local PACKED_BITWISE = set {"&", "|", "^"}

local function packedBitwiseProse(op, rhsText)
    if op == "&" then
        return "Clears bits (sets to 0) where " .. rhsText .. " is 0"
    end
    if op == "|" then
        return "Sets bits (to 1) where " .. rhsText .. " is 1"
    end
    if op == "^" then
        return "Toggles bits where " .. rhsText .. " is 1"
    end
    return nil
end

local ANDN_LAST = set{
    'pandn', 'andnps', 'andnpd',
    'vpandn', 'vandnps', 'vandnpd', 'andn'
}

add(mk('andn', 1, ANDN_LAST, function(w, s, e)
    local o = recOps(w[e])
    local m = w[e].mnem
    local d, a, b
    if m == 'andn' then                      -- BMI, GPR: andn dst, src1, src2
    if #o ~= 3 then return nil end
    d, a, b = o[1], o[2], o[3]
elseif m:sub(1,1) == 'v' then
    if #o ~= 3 then return nil end
    d, a, b = o[1], o[2], o[3]
else
    if #o ~= 2 then return nil end
    d, a, b = o[1], o[1], o[2]
end
return {d = d, a = a, b = b, m = m}
end,
function(w, s, e, c)
    local rd = ri(c.d)
    if rd == nil then return nil end

    local lhs, A, B

    if rd.kind == 'vec' then
        -- packed128Text only models 128 bits; refuse ymm/zmm rather than mislabel.
        if rd.w > 16 then return nil end
        lhs = packed128Text(c.d)
        A   = packed128Text(c.a)
        B   = packed128Text(c.b)
    else
        local width = rd.w
        local function operand(o)
            if isMem(o) then return memTyped(width, o) end
            return srcExprWidth(o)
        end
        lhs = dstExpr(c.d)
        A   = operand(c.a)
        B   = operand(c.b)
    end

    if lhs == nil or A == nil or B == nil then return nil end

    local rhs  = '(~' .. A .. ') & ' .. B
    local body = '   // AND-NOT: clears each bit where the corresponding bit of ' ..
    A .. ' is 1; keeps bits where ' .. A .. ' is 0 and ' .. B .. ' is 1'

    local note
    if c.m == 'andn' then
        note = body .. '; SF/ZF from result, CF=OF=0, PF/AF UNDEFINED'
    else
        note = body .. '; bitwise across the full 128-bit operand; no EFLAGS'
    end

    return lhs .. ' = ' .. gprWiden(rhs, c.d) .. note .. truncNote(c.d)
end, nil, 3))

add(
mk(
"packed_arith",
1,
PACKED_ARITH_LAST,
function(w, s, e)
    local o = recOps(w[e])
    local m = w[e].mnem
    local base = m:gsub("^v", "")
    local op = PACKED_OP_BASE[base]

    if op == nil then
        return nil
    end

    -- Guard against unsupported widths (YMM/ZMM) that packed128Text() cannot render correctly.
    local rd = ri(o[1])
    if rd and rd.kind == "vec" and rd.w > 16 then
        return nil
    end

    if #o == 2 then
        -- Legacy SSE destructive form: mulps xmm1, xmm2/m128
        if m:sub(1, 1) == "v" then
            return nil
        end
        if not vecReg(o[1]) then
            return nil
        end
        if not (vecReg(o[2]) or isMem(o[2])) then
            return nil
        end

        return {
            o = o,
            m = m,
            op = op,
            form = "legacy"
        }
    elseif #o == 3 then
        -- VEX three-operand form: vmulps xmm1, xmm2, xmm3/m128
        if m:sub(1, 1) ~= "v" then
            return nil
        end
        if not vecReg(o[1]) then
            return nil
        end
        if not vecReg(o[2]) then
            return nil
        end
        if not (vecReg(o[3]) or isMem(o[3])) then
            return nil
        end

        return {
            o = o,
            m = m,
            op = op,
            form = "vex"
        }
    end

    return nil
end,
function(w, s, e, c)
    local d, a, b

    if c.form == "legacy" then
        d, a, b = c.o[1], c.o[1], c.o[2]
    else
        d, a, b = c.o[1], c.o[2], c.o[3]
    end

    local lhs = packed128Text(d)
    local rhs1 = packed128Text(a)
    local rhs2 = packed128Text(b)

    local expr

    if c.op == "min" or c.op == "max" then
        expr = c.op .. "(" .. rhs1 .. ", " .. rhs2 .. ")"
    else
        expr = rhs1 .. " " .. c.op .. " " .. rhs2
    end

    local lane, lanes = packedLaneDesc(c.m)
    local note

    if PACKED_BITWISE[c.op] then
        -- Bitwise ops act on raw bits; ps/pd suffix doesn't change bitwise nature.
        note = "bitwise across full 128-bit operand; lane type irrelevant"

        local bitProse = packedBitwiseProse(c.op, rhs2)
        if bitProse ~= nil then
            note = bitProse .. "; " .. note
        end
    else
        note = "per-lane " .. lane
        if lanes > 0 then
            note = note .. "; " .. lanes .. " lanes"
        end
    end

    if c.form == "vex" then
        note = note .. "; VEX 3-operand form"
    else
        note = note .. "; legacy destructive form"
    end

    note = note .. "; no EFLAGS"

    local integerLane = lane:match("^i")
    if integerLane and (c.op == "+" or c.op == "-") then
        note = note .. "; wraps on overflow, no saturation"
    end

    if c.op == "/" then
        note = note .. "; IEEE divide behaviour/MXCSR not modelled"
    end

    return lhs .. " = " .. expr .. "   // " .. note
end,
nil,
3
)
)

local PACKED_UNARY = {
    sqrtps  = {fn = 'sqrt',  ty = 'f32', lanes = 4},
    sqrtpd  = {fn = 'sqrt',  ty = 'f64', lanes = 2},
    rcpps   = {fn = 'rcp',   ty = 'f32', lanes = 4},
    rsqrtps = {fn = 'rsqrt', ty = 'f32', lanes = 4}
}
local PACKED_UNARY_LAST = {}
for base in pairs(PACKED_UNARY) do
    PACKED_UNARY_LAST[base]        = true
    PACKED_UNARY_LAST['v' .. base] = true
end

add(mk('packed_unary', 1, PACKED_UNARY_LAST, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local m    = w[e].mnem
    local base = m:gsub('^v', '')
    local spec = PACKED_UNARY[base]
    if spec == nil then return nil end
    local rd = ri(o[1])
    if rd == nil or rd.kind ~= 'vec' or rd.w > 32 then return nil end
    if not (vecReg(o[2]) or isMem(o[2])) then return nil end
    return {d = o[1], s = o[2], m = m, base = base, w = rd.w, spec = spec}
end,
function(w, s, e, c)
    local vt = (c.w == 32) and 'v256' or 'v128'
    local function vecText(o)
        if isMem(o) then return vt .. '[' .. (memInner(o) or '?') .. ']' end
        if vecReg(o) then return vt .. ' ' .. cell(o) end
        return rawSrc(o)
    end

    local groups = (c.w == 32) and 2 or 1
    local lanes  = c.spec.lanes * groups
    local note = '   // ' .. c.m .. ', ' ..
    ((c.w == 32) and '256-bit' or '128-bit') ..
    '; per-lane ' .. c.spec.ty .. ', ' .. lanes .. ' lanes; no EFLAGS'

    if c.base == 'rcpps' or c.base == 'rsqrtps' then
        note = note .. '; APPROXIMATE, |relative error| <= 1.5*2^-12' ..
        '; NOT affected by MXCSR rounding'
    else
        note = note .. '; IEEE-exact, MXCSR rounding applies'
    end

    if c.m:sub(1, 1) == 'v' then
        note = note .. '; bits above ' .. (c.w * 8) .. ' ZEROED'
    else
        note = note .. '; bits above 128 UNCHANGED (legacy SSE)'
    end

    return vecText(c.d) .. ' = ' .. c.spec.fn .. '(' .. vecText(c.s) .. ')' .. note
end, nil, 3))

local MOV_PACKED_BASE = {
    movaps = true,
    movups = true,
    movdqa = true,
    movdqu = true
}

local MOV_PACKED_LAST = {}

for base in pairs(MOV_PACKED_BASE) do
    MOV_PACKED_LAST[base] = true
    MOV_PACKED_LAST["v" .. base] = true
end

local function movAlignNote(m)
    local b = m:gsub("^v", "")

    if b == "movaps" or b == "movdqa" then
        return "aligned 128-bit move; memory operand must be 16-byte aligned"
    end

    if b == "movups" or b == "movdqu" then
        return "unaligned 128-bit move; memory operand may be unaligned"
    end

    return "128-bit packed move"
end

add(
mk(
"mov_packed",
1,
MOV_PACKED_LAST,
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end

    local dst = o[1]
    local src = o[2]

    local dstOk = vecReg(dst) or isMem(dst)
    local srcOk = vecReg(src) or isMem(src)

    if not dstOk or not srcOk then
        return nil
    end
    if isMem(dst) and isMem(src) then
        return nil
    end

    return {
        o = o,
        m = w[e].mnem
    }
end,
function(w, s, e, c)
    local dst = packed128Text(c.o[1])
    local src = packed128Text(c.o[2])

    local hasMem = isMem(c.o[1]) or isMem(c.o[2])
    local note

    if hasMem then
        note = movAlignNote(c.m)
    else
        note = "register-to-register 128-bit move"
    end

    if c.m:sub(1, 1) == "v" then
        note = note .. "; VEX form; upper YMM bits zeroed"
    end

    note = note .. "; no EFLAGS"

    return dst .. " = " .. src .. "   // " .. note
end,
nil,
2
)
)

add(mk('cmovcc', 1, CMOVCC_LAST, function(w, s, e)
    local cc = ccOf(w[e].mnem)
    if cc == nil then return nil end
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local srcIdx, expr, note, historical, blkM, blkA, blkWhy =
        nearestResolvableFlagWriter(w, e, cc)
    return {d = o[1], s = o[2], cc = cc, expr = expr, note = note,
            historical = historical, srcIdx = srcIdx,
            blkM = blkM, blkA = blkA, blkWhy = blkWhy}
end,
function(w, s, e, c)
    local rd = ri(c.d)
    local width
    if rd ~= nil then width = rd.w
    else width = memWidth(c.d) or widthFromBytes(w[e].bytes) end
    if width == nil then return nil end

    local widen = (rd ~= nil and rd.kind == 'int' and rd.w == 4)

    local function arm(o)
        local t
        if isMem(o) then
            t = memTyped(width, o)
        else
            t = typedSrc(o)
        end
        if t == nil then return nil end
        if widen then return 'zx(' .. t .. ')' end
        return t
    end

    local A, B = arm(c.s), arm(c.d)
    if A == nil or B == nil then return nil end

    local lhs
    if isMem(c.d) then lhs = memTyped(width, c.d)
    elseif widen then lhs = 'u64 ' .. cell(c.d)
    else lhs = dstExpr(c.d) end
    if lhs == nil then return nil end

    local suffix = '   // source ALWAYS read, even when not taken'
    if c.expr then
        suffix = suffix .. '; flags set at ' .. addrText(w[c.srcIdx].a)
        if c.note then suffix = suffix .. '; ' .. c.note end
        if c.historical then suffix = suffix .. '; historical values, not current' end
    elseif c.blkM then
        suffix = suffix .. '; flags last written by ' .. c.blkM ..
            ' at ' .. addrText(c.blkA) .. '; ' ..
            (c.blkWhy or 'condition not expressible')
    else
        suffix = suffix .. '; flags set earlier, source unresolved'
    end

    if widen then
        suffix = suffix .. '; upper 32 bits of ' .. cell(c.d) ..
            ' ZEROED even when the move is NOT taken'
    elseif rd ~= nil and rd.kind == 'int' and not rd.full then
        suffix = suffix .. '; other bytes of ' .. cell(c.d) .. ' UNCHANGED'
    end

    local cond = c.expr or CCEXPR[c.cc]
    return lhs .. ' = (' .. cond .. ') ? ' .. A .. ' : ' .. B .. suffix
end, nil, 3))

add(mk('shuffle', 1, set{
    'shufps','shufpd','pshufd','pshuflw','pshufhw',
    'vshufps','vshufpd','vpshufd','vpshuflw','vpshufhw'
}, function(w, s, e)
    local o = shuffleOps(w[e])
    if #o < 3 then return nil end
    local imm = immOf(o[#o])
    if imm == nil then return nil end
    local rd = ri(o[1])
    if rd == nil or rd.kind ~= 'vec' then return nil end
    if rd.w > 32 then return nil end          -- AVX-512 still refused
    return {d = o[1], ops = o, imm = imm % 256, m = w[e].mnem, w = rd.w}
end,
function(w, s, e, c)
    local o, imm, m = c.ops, c.imm, c.m
    local base   = m:gsub('^v', '')
    local groups = (c.w == 32) and 2 or 1
    local immTxt = string_format('0x%02X', imm)

    local function laneText(src, idx)
        if isMem(src) then
            return 'mem[' .. (memInner(src) or '?') .. '][' .. idx .. ']'
        end
        return cell(src) .. '[' .. idx .. ']'
    end

    local parts = {}
    local function put(i, txt)
        parts[#parts + 1] = cell(c.d) .. '[' .. i .. '] = ' .. txt
    end

    if base == 'pshufd' then
        local src = o[2]
        for g = 0, groups - 1 do
            local off = g * 4
            for i = 0, 3 do
                put(off + i, laneText(src, off + math.floor(imm / (4^i)) % 4))
            end
        end

    elseif base == 'shufps' then
        local s1, s2
        if #o >= 4 then
            s1, s2 = o[2], o[3]           -- VEX: dst, src1, src2, imm
        else
            s1, s2 = c.d, o[2]            -- legacy: dst is also src1
        end
        for g = 0, groups - 1 do
            local off = g * 4
            for i = 0, 3 do
                local sel = math.floor(imm / (4^i)) % 4
                put(off + i, laneText((i < 2) and s1 or s2, off + sel))
            end
        end

    elseif base == 'shufpd' then
        local s1, s2
        if #o >= 4 then
            s1, s2 = o[2], o[3]
        else
            s1, s2 = c.d, o[2]
        end
        local memForm = isMem(s2)
        for g = 0, groups - 1 do
            local off = g * 2
            for i = 0, 1 do
                local sel = math.floor(imm / (2^(g*2 + i))) % 2
                if memForm then
                    put(off + i, laneText((sel == 0) and s1 or s2, off + i))
                else
                    put(off + i, laneText((i == 0) and s1 or s2, off + sel))
                end
            end
        end

    elseif base == 'pshuflw' or base == 'pshufhw' then
        local high = (base == 'pshufhw')
        for g = 0, groups - 1 do
            local off = g * 8
            for i = 0, 7 do
                local inHigh = (i >= 4)
                local doShuf = (high and inHigh) or ((not high) and not inHigh)
                if doShuf then
                    local sel      = math.floor(imm / (4^(i % 4))) % 4
                    local shufBase = high and (off + 4) or off
                    put(off + i, laneText(o[2], shufBase + sel))
                else
                    put(off + i, laneText(o[2], off + i))
                end
            end
        end
    else
        return nil
    end

    local width = (c.w == 32) and '256-bit, 2 x 128-bit lane groups' or '128-bit'
    return table.concat(parts, '; ') .. '   // ' .. m .. ', ' .. width .. ', imm=' .. immTxt
end, nil, 3))

add(mk('pshufb', 1, set{'pshufb', 'vpshufb'}, function(w, s, e)
    local o = recOps(w[e])
    local m = w[e].mnem
    local d, src, mask
    if m:sub(1, 1) == 'v' then
        if #o ~= 3 then return nil end
        d, src, mask = o[1], o[2], o[3]
    else
        if #o ~= 2 then return nil end
        d, src, mask = o[1], o[1], o[2]
    end
    local rd = ri(d)
    if rd == nil or rd.kind ~= 'vec' or rd.w > 32 then return nil end
    return {d = d, src = src, mask = mask, n = rd.w, m = m}
end,
function(w, s, e, c)
    local inner = memInnerRaw(c.mask)
    local hex   = inner and inner:match('^%s*(%x+)%s*$')
    local tbl   = nil
    if hex then
        local a = tonumber(hex, 16)
        if a then
            local ok, t = pcall(readBytes, a, c.n, true)
            if ok and type(t) == 'table' and #t == c.n then tbl = t end
        end
    end

    if tbl then
        local parts = {}
        for i = 1, c.n do
            local b, di = tbl[i], i - 1
            if b >= 128 then
                parts[#parts + 1] = cell(c.d) .. '[' .. di .. '] = 0'
            else
                local grp = math.floor(di / 16) * 16
                parts[#parts + 1] = cell(c.d) .. '[' .. di .. '] = ' ..
                cell(c.src) .. '[' .. (grp + (b % 16)) .. ']'
            end
        end
        return table.concat(parts, '; ') ..
        '   // ' .. c.m .. '; mask READ from memory at annotation time - may be stale'
    end

    return 'each byte i: ' .. cell(c.d) .. '[i] = (' .. rawSrc(c.mask) ..
    '[i] & 0x80) ? 0 : ' .. cell(c.src) .. '[laneBase(i) + (' ..
    rawSrc(c.mask) .. '[i] & 0x0F)]' ..
    '   // ' .. c.m .. '; index selects within each 16-byte lane; mask NOT read'
end, nil, 3))

add(
mk(
"unpck",
1,
set {
    "unpcklps",
    "unpckhps",
    "punpcklqdq",
    "punpckhqdq",
    "unpcklpd",
    "unpckhpd"
},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then
        return nil
    end
    return {d = o[1], s = o[2], hi = w[e].mnem:find("h", 1, true) ~= nil}
end,
function(w, s, e, c)
    return dstExpr(c.d) ..
    " = interleave(" ..
    srcExpr(c.d) .. ", " .. srcExpr(c.s) .. ", " .. (c.hi and "HIGH" or "LOW") .. " halves)"
end,
nil,
3
)
)

add(mk('movdup', 1,
set{'movddup','movsldup','movshdup','vmovddup','vmovsldup','vmovshdup'},
function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local m    = w[e].mnem
    local base = m:gsub('^v', '')
    local rd = ri(o[1])
    if rd == nil or rd.kind ~= 'vec' or rd.w > 32 then return nil end
    if not (vecReg(o[2]) or isMem(o[2])) then return nil end
    return {d = o[1], s = o[2], base = base, m = m, w = rd.w}
end,
function(w, s, e, c)
    local groups = (c.w == 32) and 2 or 1
    local D = cell(c.d)

    local function laneText(idx)
        if isMem(c.s) then
            return 'mem[' .. (memInner(c.s) or '?') .. '][' .. idx .. ']'
        end
        return cell(c.s) .. '[' .. idx .. ']'
    end

    local parts = {}
    local function put(i, txt) parts[#parts + 1] = D .. '[' .. i .. '] = ' .. txt end
        local note

        if c.base == 'movddup' then
            for g = 0, groups - 1 do
                local off = g * 2
                put(off,     laneText(off))
                put(off + 1, laneText(off))
            end
            note = 'f64 lanes; low quadword of each 128-bit lane duplicated'

        elseif c.base == 'movsldup' then
            for g = 0, groups - 1 do
                local off = g * 4
                put(off,     laneText(off))
                put(off + 1, laneText(off))
                put(off + 2, laneText(off + 2))
                put(off + 3, laneText(off + 2))
            end
            note = 'f32 lanes; each even lane duplicated into the following odd lane'

        else
            for g = 0, groups - 1 do
                local off = g * 4
                put(off,     laneText(off + 1))
                put(off + 1, laneText(off + 1))
                put(off + 2, laneText(off + 3))
                put(off + 3, laneText(off + 3))
            end
            note = 'f32 lanes; each odd lane duplicated into the preceding even lane'
        end

        local width = (c.w == 32) and '256-bit, 2 x 128-bit lane groups' or '128-bit'
        local tail = '; no flags'
        if c.m:sub(1, 1) == 'v' then tail = tail .. '; bits above 128 ZEROED' end
        if c.base == 'movddup' and isMem(c.s) then
            tail = tail .. '; memory operand is m64 per 128-bit lane'
        end
        return table.concat(parts, '; ') .. '   // ' .. c.m .. ', ' .. width ..
        '; ' .. note .. tail
    end, nil, 3))

    add(mk('mov_partial64', 1,
    set{'movlps','movhps','movlpd','movhpd','vmovlps','vmovhps','vmovlpd','vmovhpd'},
    function(w, s, e)
        local o    = recOps(w[e])
        local m    = w[e].mnem
        local base = m:gsub('^v', '')
        local high = (base == 'movhps' or base == 'movhpd')
        local ty   = (base == 'movlpd' or base == 'movhpd') and 'f64' or 'f32'
        local vex  = (m:sub(1, 1) == 'v')

        -- VEX load: dst, src1, m64  (preserved half comes from src1)
        if vex and #o == 3 then
            if not vecReg(o[1]) or not vecReg(o[2]) or not isMem(o[3]) then return nil end
            local rd = ri(o[1])
            if rd.w ~= 16 then return nil end
            return {form = 'vload', d = o[1], keep = o[2], mem = o[3],
            high = high, ty = ty, m = m}
        end

        if #o ~= 2 then return nil end
        local d, src = o[1], o[2]
        if isMem(d) and vecReg(src) then
            local rs = ri(src)
            if rs.w ~= 16 then return nil end
            return {form = 'store', reg = src, mem = d, high = high, ty = ty, m = m}
        elseif vecReg(d) and isMem(src) then
            local rd = ri(d)
            if rd.w ~= 16 then return nil end
            return {form = 'load', reg = d, mem = src, high = high, ty = ty, m = m}
        end
        return nil
    end,
    function(w, s, e, c)
        local inner = memInner(c.mem)
        if inner == nil then return nil end
        local mem = 'u64[' .. inner .. ']'

        local lo, hi, keepLo, keepHi
        if c.high then
            lo, hi, keepLo, keepHi = 8, 15, 0, 7
        else
            lo, hi, keepLo, keepHi = 0, 7, 8, 15
        end

        local laneNote = (c.ty == 'f64')
        and ('one f64 lane (' .. (c.high and 'lane 1' or 'lane 0') .. ')')
        or  ('two f32 lanes (' .. (c.high and 'lanes 2..3' or 'lanes 0..1') .. ')')

        if c.form == 'store' then
            local D = cell(c.reg)
            return mem .. ' = ' .. D .. '[' .. lo .. '..' .. hi .. ']' ..
            '   // ' .. c.m .. ' store: 8 bytes only; ' .. laneNote ..
            '; source register unchanged; no flags'
        end

        local D = cell(c.form == 'vload' and c.d or c.reg)
        local lhs = D .. '[' .. lo .. '..' .. hi .. '] = ' .. mem
        local keepTxt
        if c.form == 'vload' then
            local K = cell(c.keep)
            keepTxt = '; ' .. D .. '[' .. keepLo .. '..' .. keepHi .. '] = ' ..
            K .. '[' .. keepLo .. '..' .. keepHi .. ']'
        else
            keepTxt = '; ' .. D .. '[' .. keepLo .. '..' .. keepHi .. '] preserved'
        end
        local tail = '; no flags'
        if c.m:sub(1, 1) == 'v' then tail = tail .. '; bits above 128 ZEROED' end
        return lhs .. keepTxt .. '   // ' .. c.m .. ' load: 8 bytes only; ' ..
        laneNote .. tail
    end, nil, 3))

    add(mk('movhlps_pair', 1, set{'movlhps','movhlps','vmovlhps','vmovhlps'},
    function(w, s, e)
        local o    = recOps(w[e])
        local m    = w[e].mnem
        local base = m:gsub('^v', '')
        local vex  = (m:sub(1, 1) == 'v')
        if vex then
            if #o ~= 3 then return nil end
        else
            if #o ~= 2 then return nil end
        end
        for i = 1, #o do
            local r = ri(o[i])
            if r == nil or r.kind ~= 'vec' or r.w ~= 16 then return nil end
        end
        return {o = o, up = (base == 'movlhps'), vex = vex, m = m}
    end,
    function(w, s, e, c)
        local o = c.o
        local D = cell(o[1])
        local keep, move
        if c.vex then
            keep, move = cell(o[2]), cell(o[3])
        else
            keep, move = D, cell(o[2])
        end

        local parts
        if c.up then
            parts = D .. '[2] = ' .. move .. '[0]; ' .. D .. '[3] = ' .. move .. '[1]'
            if c.vex then
                parts = parts .. '; ' .. D .. '[0] = ' .. keep .. '[0]; ' ..
                D .. '[1] = ' .. keep .. '[1]'
            else
                parts = parts .. '; ' .. D .. '[0..1] preserved'
            end
        else
            parts = D .. '[0] = ' .. move .. '[2]; ' .. D .. '[1] = ' .. move .. '[3]'
            if c.vex then
                parts = parts .. '; ' .. D .. '[2] = ' .. keep .. '[2]; ' ..
                D .. '[3] = ' .. keep .. '[3]'
            else
                parts = parts .. '; ' .. D .. '[2..3] preserved'
            end
        end

        local note = '   // ' .. c.m .. ': 64-bit half move; no memory read; no flags'
        if c.vex then note = note .. '; bits above 128 ZEROED' end
        return parts .. note
    end, nil, 3))

    add(
    mk(
    "convert",
    1,
    set {
        "cvtsi2ss",
        "cvtsi2sd",
        "cvtss2si",
        "cvtsd2si",
        "cvttss2si",
        "cvttsd2si",
        "cvtss2sd",
        "cvtsd2ss",
        "cvtps2dq",
        "cvtdq2ps",
        "cvttps2dq"
    },
    function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 2 then
            return nil
        end
        if not isReg(o[1]) then
            return nil
        end
        return {d = o[1], s = o[2], m = w[e].mnem}
    end,
    function(w, s, e, c)
        local trunc = c.m:find("cvtt", 1, true) ~= nil
        local toF = c.m:match("2ss$") or c.m:match("2sd$") or c.m:match("2ps$")
        local ty = toF and (c.m:match("sd$") and "f64" or "f32") or "i32"

        return dstExpr(c.d, toF == nil) ..
        " = " ..
        ty ..
        "(" ..
        srcExpr(c.s) ..
        ")" ..
        (trunc and "   // TRUNCATES toward zero" or "   // uses MXCSR rounding mode") ..
        (toF and "" or "   // destination integer width depends on REX.W: not resolved")
    end,
    nil,
    3
    )
    )

    add(
    mk(
    "fcmp",
    1,
    set {"comiss", "comisd", "ucomiss", "ucomisd"},
    function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 2 then
            return nil
        end
        return {a = o[1], b = o[2], u = w[e].mnem:sub(1, 1) == "u", m = w[e].mnem}
    end,
    function(w, s, e, c)
        local a = floatCmpOperand(c.a, c.m) or rawSrc(c.a)
        local b = floatCmpOperand(c.b, c.m) or rawSrc(c.b)

        return "fl = fcmp(" ..
        a ..
        ", " ..
        b ..
        ")" ..
        "   // NaN sets PF=CF=ZF=1; jb would be TAKEN for NaN" ..
        (c.u and "; quiet" or "; SIGNALS on QNaN")
    end,
    nil,
    3
    )
    )

    add(mk('fcmp_branch', 3, set{'ja','jb','jae','jbe','je','jne'},
    function(w, s, e)
        if not FLOAT_CMP_MNEMS[w[s].mnem] then return nil end
        local pj = w[s + 1].mnem
        if pj ~= 'jp' and pj ~= 'jnp' then return nil end
        local cc = ccOf(w[e].mnem)
        if cc == nil then return nil end
        local o = recOps(w[s])
        if #o ~= 2 then return nil end
        return {a = o[1], b = o[2], cc = cc, m = w[s].mnem,
        ordered = (pj == 'jp'), nanAddr = w[s + 1].a}
    end,
    function(w, s, e, c)
        local function operand(o)
            local r = ri(o)
            if r ~= nil and r.kind == 'vec' then
                local lw = floatCmpLaneWidth(c.m)
                local ty = (lw == 8) and 'f64' or 'f32'
                return ty .. ' ' .. cell(o) .. '[0..' .. (lw - 1) .. ']'
            end
            return floatSrc(o, c.m)
        end

        local A, B = operand(c.a), operand(c.b)
        if A == nil or B == nil then return nil end
        local target = tgtText(w[e].ops)

        if not c.ordered then
            -- jnp fell through: UNORDERED only. COMISS/COMISD set CF=ZF=PF=1,
            -- SF=OF=AF=0. The branch decision is therefore constant.
            local taken = ({e = true,  z = true,  ne = false, nz = false,
            b = true,  c = true,  nae = true,
            ae = false, nb = false, nc = false,
            be = true, na = true,
            a = false, nbe = false})[c.cc]
            local facts = '   // jnp fell through, so UNORDERED; CF=ZF=PF=1, SF=OF=0'
            if taken == true then
                return 'goto ' .. target .. '   // ALWAYS taken on this path' .. facts
            elseif taken == false then
                return 'no jump   // NEVER taken on this path' .. facts
            end
            return w[e].mnem .. '   // unordered path; decision not resolved' .. facts
        end

        local op = CCOP[c.cc] or '?'
        return 'if (' .. A .. ' ' .. op .. ' ' .. B .. ') goto ' .. target ..
        '   // ORDERED only; unordered path at ' .. addrText(c.nanAddr) ..
        '; ' .. ((c.m:sub(1, 1) == 'u') and 'quiet NaN' or 'signals on QNaN')
    end,
    function(w, s, e, c)
        return flagsLive(w, s + 1, e, CC[c.cc])
    end, 1))

    add(
    mk(
    "fma",
    1,
    nil,
    function(w, s, e)
        local m = w[e].mnem
        if not m:match("^vf[n]?m[addsub]+%d%d%d") then
            return nil
        end

        local o = recOps(w[e])
        if #o ~= 3 then
            return nil
        end

        local order = m:match("(%d%d%d)")
        if order ~= "132" and order ~= "213" and order ~= "231" then
            return nil
        end

        return {o = o, order = order, m = m}
    end,
    function(w, s, e, c)
        local d, a, b = c.o[1], c.o[2], c.o[3]
        local mul1, mul2, addend

        if c.order == "132" then
            mul1, mul2, addend = d, b, a
        elseif c.order == "213" then
            mul1, mul2, addend = a, d, b
        else
            mul1, mul2, addend = a, b, d
        end

        local neg = c.m:find("nm", 1, true) ~= nil and "-" or ""
        local sub = c.m:find("sub", 1, true) ~= nil

        return dstExpr(d) ..
        " = " ..
        neg ..
        "fma(" ..
        srcExpr(mul1) ..
        ", " ..
        srcExpr(mul2) ..
        ", " ..
        (sub and "-" or "") ..
        srcExpr(addend) .. ")   // single rounding; order " .. c.order
    end,
    nil,
    3
    )
    )

    add(
    mk(
    "mask_extract",
    1,
    set {"movmskps", "movmskpd", "pmovmskb", "vpmovmskb"},
    function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 2 then
            return nil
        end
        return {d = o[1], s = o[2], m = w[e].mnem}
    end,
    function(w, s, e, c)
        local n = c.m:find("pmovmskb", 1, true) and 16 or (c.m == "movmskpd" and 2 or 4)
        return dstExpr(c.d, true) ..
        " = signbits(" .. srcExpr(c.s) .. ", " .. n .. ")   // one bit per lane, packed low"
    end,
    nil,
    3
    )
    )

    add(
    mk(
    "ptest",
    1,
    set {"ptest", "vptest"},
    function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 2 then
            return nil
        end
        return {a = o[1], b = o[2]}
    end,
    function(w, s, e, c)
        return "fl.zf = (" ..
        srcExpr(c.a) ..
        " & " ..
        srcExpr(c.b) ..
        ") == 0; fl.cf = (~" .. srcExpr(c.a) .. " & " .. srcExpr(c.b) .. ") == 0   // no dst write"
    end,
    nil,
    3
    )
    )

    local PCMP_LANE = {
        b = {bits = 8,  ty = 'i8'},
        w = {bits = 16, ty = 'i16'},
        d = {bits = 32, ty = 'i32'},
        q = {bits = 64, ty = 'i64'}
    }

    local PACKED_CMP_LAST = {}
    for _, k in ipairs{'eq', 'gt'} do
        for _, s in ipairs{'b', 'w', 'd', 'q'} do
            local b = 'pcmp' .. k .. s
            PACKED_CMP_LAST[b]        = true
            PACKED_CMP_LAST['v' .. b] = true
        end
    end

    add(mk('packed_cmp', 1, PACKED_CMP_LAST, function(w, s, e)
        local m    = w[e].mnem
        local base = m:gsub('^v', '')
        local kind, suf = base:match('^pcmp(eq)([bwdq])$')
        if kind == nil then
            kind, suf = base:match('^pcmp(gt)([bwdq])$')
        end
        if kind == nil then return nil end

        local lane = PCMP_LANE[suf]
        if lane == nil then return nil end

        local o    = recOps(w[e])
        local vex  = (m:sub(1, 1) == 'v')
        local want = vex and 3 or 2
        if #o ~= want then return nil end

        local rd = ri(o[1])
        if rd == nil or rd.kind ~= 'vec' or rd.w > 32 then return nil end

        local a = vex and o[2] or o[1]
        local b = o[want]
        if not (vecReg(a) or isMem(a)) then return nil end
        if not (vecReg(b) or isMem(b)) then return nil end

        return {d = o[1], a = a, b = b, m = m, kind = kind,
        lane = lane, w = rd.w, vex = vex}
    end,
function(w, s, e, c)
    local bytes = c.w
    local step  = c.lane.bits / 8
    local rty   = c.lane.ty
    local wty   = ({[1] = 'u8', [2] = 'u16', [4] = 'u32', [8] = 'u64'})[step]
    local ones  = ({[1] = '0xFF', [2] = '0xFFFF',
                    [4] = '0xFFFFFFFF', [8] = '0xFFFFFFFFFFFFFFFF'})[step]
    local D     = cell(c.d)
    local top   = step - 1

    local function operand(o)
        if isMem(o) then
            return rty .. '[' .. (memInner(o) or '?') .. ' + i]'
        end
        return rty .. ' ' .. cell(o) .. '[i..i+' .. top .. ']'
    end

    local A, B = operand(c.a), operand(c.b)
    local op   = (c.kind == 'eq') and '==' or '>'
    local slice = wty .. ' ' .. D .. '[i..i+' .. top .. ']'

    local body = 'for (i=0; i<' .. bytes .. '; i+=' .. step .. ') { ' ..
        'if (' .. A .. ' ' .. op .. ' ' .. B .. ') { ' .. slice .. ' = ' .. ones .. ' } ' ..
        'else { ' .. slice .. ' = 0x0 } }'

    local note = '   // ' .. c.m .. '; ' ..
        string_format('%d', bytes / step) .. ' x ' .. rty .. ' lanes' ..
        '; i is a BYTE index, ranges inclusive' ..
        '; read as ' .. rty .. ', written as ' .. wty .. ' mask' ..
        '; ' .. ones .. ' = all bits 1, 0x0 = all bits 0'

    if c.kind == 'gt' then
        note = note .. '; SIGNED comparison'
    else
        note = note .. '; equality is bit-exact, signedness irrelevant'
    end
    note = note .. '; no EFLAGS'

    if not c.vex and cell(c.a) == D then
        note = note .. '; legacy: dst is also src1, each lane read before written'
    end
    if c.vex then
        note = note .. '; bytes above ' .. bytes .. ' ZEROED'
    else
        note = note .. '; bytes above 16 UNCHANGED (legacy SSE)'
    end

    return body .. note
end, nil, 3))

    add(
    mk(
    "vec_zero_load",
    1,
    set {"movd", "movq", "vmovd", "vmovq"},
    function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 2 then
            return nil
        end
        return {d = o[1], s = o[2], w = (w[e].mnem:find("q", 1, true) and 8 or 4)}
    end,
    function(w, s, e, c)
        if isMem(c.d) then
            local src = isMem(c.s) and (tyOf(c.w) .. "[" .. memInner(c.s) .. "]") or srcExpr(c.s)
            return tyOf(c.w) .. "[" .. memInner(c.d) .. "] = " .. src
        end

        local src = isMem(c.s) and (tyOf(c.w) .. "[" .. memInner(c.s) .. "]") or srcExpr(c.s)

        return cell(c.d) .. "[0.." .. (c.w - 1) .. "] = " .. src .. "   // upper lanes CLEARED to zero"
    end,
    nil,
    3
    )
    )

    do
        local sufs = {'eq','lt','le','unord','neq','nlt','nle','ord',''}
        for i = 1, #sufs do
            for _, wid in ipairs{'ps','pd'} do
                local b = 'cmp' .. sufs[i] .. wid
                DESTW[b]        = true;  NOFLAGS[b]        = true
                DESTW['v' .. b] = true;  NOFLAGS['v' .. b] = true
            end
        end
    end

    do
        for _, k in ipairs{'eq', 'gt'} do
            for _, s in ipairs{'b', 'w', 'd', 'q'} do
                DESTW['pcmp' .. k .. s] = true
            end
        end
    end
	
	do
    local mirror = {
        'andpd','andps','orpd','orps',
        'paddb','paddw','paddd','paddq',
        'psubb','psubw','psubd','psubq',
        'pshufb','movddup','movsldup','movshdup',
        'movlhps','movhlps','movlps','movhps','movlpd','movhpd'
    }
    for i = 1, #mirror do
        local b = mirror[i]
        NOFLAGS[b] = true;  NOFLAGS['v' .. b] = true
        DESTW[b]   = true;  DESTW['v' .. b]   = true
    end
end

do
    local cvts = {'cvtss2si','cvtsd2si','cvttss2si','cvttsd2si',
                  'cvtsi2ss','cvtsi2sd','cvtss2sd','cvtsd2ss',
                  'cvtps2dq','cvtdq2ps','cvttps2dq','cvtpd2dq','cvtdq2pd',
                  'vcvtss2si','vcvtsd2si','vcvttss2si','vcvttsd2si',
                  'vcvtsi2ss','vcvtsi2sd','vcvtss2sd','vcvtsd2ss',
                  'vcvtps2dq','vcvtdq2ps','vcvttps2dq','vcvtpd2dq','vcvtdq2pd'}
    for i = 1, #cvts do NOFLAGS[cvts[i]] = true end
end

    local CMP_PRED = {
        [0] = {suf = 'eq',    inner = '==', neg = false},
        [1] = {suf = 'lt',    inner = '<',  neg = false},
        [2] = {suf = 'le',    inner = '<=', neg = false},
        [3] = {suf = 'unord', special = 'unord'},
        [4] = {suf = 'neq',   inner = '==', neg = true},
        [5] = {suf = 'nlt',   inner = '<',  neg = true},
        [6] = {suf = 'nle',   inner = '<=', neg = true},
        [7] = {suf = 'ord',   special = 'ord'}
    }

    add(mk('packed_fcmp', 1, nil, function(w, s, e)
        local m    = w[e].mnem
        local base = m:gsub('^v', '')
        local mid, wid = base:match('^cmp(%a*)(p[sd])$')
        if mid == nil then return nil end

        local o   = recOps(w[e])
        local vex = (m:sub(1, 1) == 'v')
        local pred, imm

        if mid == '' then
            imm = immOf(o[#o])
            if imm == nil or imm < 0 or imm > 7 then return nil end
            pred = CMP_PRED[imm]
        else
            for k, v in pairs(CMP_PRED) do
                if v.suf == mid then pred, imm = v, k break end
            end
        end
        if pred == nil then return nil end

        local hasImm = (mid == '')
        local want   = (vex and 3 or 2) + (hasImm and 1 or 0)
        if #o ~= want then return nil end

        local rd = ri(o[1])
        if rd == nil or rd.kind ~= 'vec' or rd.w > 32 then return nil end

        local a = vex and o[2] or o[1]
        local b = o[vex and 3 or 2]
        if not (vecReg(b) or isMem(b)) then return nil end

        return {d = o[1], a = a, b = b, m = m, wid = wid,
        w = rd.w, pred = pred, imm = imm, vex = vex}
    end,
function(w, s, e, c)
    local bytes = c.w
    local step  = (c.wid == 'pd') and 8 or 4
    local fty   = (c.wid == 'pd') and 'f64' or 'f32'
    local wty   = (step == 8) and 'u64' or 'u32'
    local ones  = (step == 8) and '0xFFFFFFFFFFFFFFFF' or '0xFFFFFFFF'
    local D     = cell(c.d)
    local top   = step - 1

    local function operand(o)
        if isMem(o) then
            return fty .. '[' .. (memInner(o) or '?') .. ' + i]'
        end
        return fty .. ' ' .. cell(o) .. '[i..i+' .. top .. ']'
    end

    local A, B = operand(c.a), operand(c.b)
    local cond
    if c.pred.special == 'unord' then
        cond = 'isnan(' .. A .. ') or isnan(' .. B .. ')'
    elseif c.pred.special == 'ord' then
        cond = 'not (isnan(' .. A .. ') or isnan(' .. B .. '))'
    elseif c.pred.neg then
        cond = 'not (' .. A .. ' ' .. c.pred.inner .. ' ' .. B .. ')'
    else
        cond = A .. ' ' .. c.pred.inner .. ' ' .. B
    end

    local slice = wty .. ' ' .. D .. '[i..i+' .. top .. ']'
    local body = 'for (i=0; i<' .. bytes .. '; i+=' .. step .. ') { ' ..
        'if (' .. cond .. ') { ' .. slice .. ' = ' .. ones .. ' } ' ..
        'else { ' .. slice .. ' = 0x0 } }'

    local note = '   // ' .. c.m .. ' (imm8=' .. c.imm .. '); ' ..
        string_format('%d', bytes / step) .. ' x ' .. fty .. ' lanes' ..
        '; i is a BYTE index, ranges inclusive' ..
        '; read as ' .. fty .. ', written as ' .. wty .. ' mask' ..
        '; ' .. ones .. ' = all bits 1, 0x0 = all bits 0; no EFLAGS'

    if not c.vex and cell(c.a) == D then
        note = note .. '; legacy: dst is also src1, each lane read before written'
    end
    if c.vex then
        note = note .. '; bytes above ' .. bytes .. ' ZEROED'
    else
        note = note .. '; bytes above 16 UNCHANGED (legacy SSE)'
    end

    return body .. note
end, nil, 3))

    ---------------------------------------------------------------- G: atomics

    add(
    mk(
    "lock_op",
    1,
    set {"lock"},
    function(w, s, e)
        local raw = trim(tgtText(w[e].ops))
        local real, rest = raw:match("^(%a+)%s*(.*)$")
        if not real then
            return nil
        end

        real = real:lower()
        if not LOCKOPS[real] then
            return nil
        end

        return {m = real, args = rest}
    end,
    function(w, s, e, c)
        return "atomic " .. c.m .. "(" .. c.args .. ")   // LOCK prefix: full barrier"
    end,
    nil,
    1
    )
    )

    add(
    mk(
    "cmpxchg",
    1,
    set {"cmpxchg", "cmpxchg8b", "cmpxchg16b"},
    function(w, s, e)
        local o = recOps(w[e])
        if #o < 1 then
            return nil
        end
        return {o = o, m = w[e].mnem}
    end,
    function(w, s, e, c)
        return "fl.zf, acc, " .. (c.o[1] or "?") .. " = cmpxchg(...)   // accumulator width = operand width"
    end,
    nil,
    1
    )
    )

    add(
    mk(
    "xchg_mem",
    1,
    set {"xchg"},
    function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 2 or not (isMem(o[1]) or isMem(o[2])) then
            return nil
        end
        return {o = o}
    end,
    function(w, s, e, c)
        return "atomic swap(" .. c.o[1] .. ", " .. c.o[2] .. ")   // xchg with memory is IMPLICITLY locked"
    end,
    nil,
    1
    )
    )

    ---------------------------------------------------------------- String instructions: REP / REPE / REPNE / REPZ / REPNZ

    local ACCNAME = {
        [1] = "al",
        [2] = "ax",
        [4] = "eax",
        [8] = "rax"
    }

    -- Build all mnemonic keys CE might show:
    --
    --   movsb
    --   rep
    --   rep movsb
    --   repe
    --   repe cmpsb
    --   repnz
    --   repnz scasd
    --
    -- This keeps the template out of the wildcard path and avoids testing it
    -- against every ordinary instruction.
    local STRING_LAST = {}

    for stem in pairs(STRING_STEMS) do
        for suf, width in pairs(STRING_WIDTHS) do
            local base = stem .. suf
            STRING_LAST[base] = true

            for pref in pairs(STRING_PREFIXES) do
                STRING_LAST[pref] = true
                STRING_LAST[pref .. " " .. base] = true
            end
        end
    end

    local function normSpaces(s)
        if type(s) ~= "string" then
            return ""
        end

        s = s:lower()
        s = s:gsub("{%a+}", "") -- strip CE colour markup if present
        s = s:gsub("%s+", " ")
        s = s:gsub("^ ", "")
        s = s:gsub(" $", "")

        return s
    end

    local function parseStringOp(rec)
        -- Accept both styles:
        --
        --   mnem = 'rep',      ops = 'cmpsb'
        --   mnem = 'rep cmpsb', ops = ''
        --
        -- and also:
        --
        --   mnem = 'repe',      ops = 'scasq'
        --   mnem = 'repe scasq', ops = ''
        local text = normSpaces((rec.mnem or "") .. " " .. (rec.ops or ""))
        if text == "" then
            return nil
        end

        local prefix
        local first = text:match("^(%a+)")

        if first and STRING_PREFIXES[first] then
            prefix = first
            text = normSpaces(text:sub(#first + 1))
        end

        local base = text:match("^(%a+)")
        if not base then
            return nil
        end

        -- String instructions have no explicit operands.
        -- If CE has shown extra text here, refuse rather than guess.
        local rest = normSpaces(text:sub(#base + 1))
        if rest ~= "" then
            return nil
        end

        local suf = base:sub(-1)
        local stem = base:sub(1, #base - 1)
        local width = STRING_WIDTHS[suf]

        if width == nil then
            return nil
        end
        if not STRING_STEMS[stem] then
            return nil
        end

        return {
            prefix = prefix,
            stem = stem,
            width = width,
            base = base,
            text = text
        }
    end

    local function stringOpText(p)
        if p.stem == "movs" then
            return "copy " .. p.width .. " bytes from [rsi] to [rdi]"
        end

        if p.stem == "stos" then
            return "store " .. ACCNAME[p.width] .. " to [rdi], " .. p.width .. " bytes"
        end

        if p.stem == "lods" then
            return "load [rsi] into " .. ACCNAME[p.width] .. ", " .. p.width .. " bytes"
        end

        if p.stem == "cmps" then
            return "compare [rsi] with [rdi], " .. p.width .. " bytes; comparison flags updated"
        end

        if p.stem == "scas" then
            return "compare " .. ACCNAME[p.width] .. " with [rdi], " .. p.width .. " bytes; comparison flags updated"
        end

        if p.stem == "ins" then
            return "input " .. p.width .. " bytes from port dx to [rdi]"
        end

        if p.stem == "outs" then
            return "output " .. p.width .. " bytes from [rsi] to port dx"
        end

        return p.base
    end

    local function stringImplicitRegs(p)
        local t = {}

        if p.stem == "movs" or p.stem == "cmps" or p.stem == "lods" or p.stem == "outs" then
            t[#t + 1] = "rsi"
        end

        if p.stem == "movs" or p.stem == "cmps" or p.stem == "stos" or p.stem == "scas" or p.stem == "ins" then
            t[#t + 1] = "rdi"
        end

        if p.stem == "stos" or p.stem == "lods" or p.stem == "scas" then
            t[#t + 1] = ACCNAME[p.width]
        end

        if p.stem == "ins" or p.stem == "outs" then
            t[#t + 1] = "dx"
        end

        t[#t + 1] = "rcx"

        return table.concat(t, ", ")
    end

    local function stringFlagsText(p)
        if p.stem == "cmps" or p.stem == "scas" then
            return "writes comparison flags"
        end

        return "no EFLAGS written"
    end

    local function stringPrefixText(p)
        local pref = p.prefix

        if pref == nil then
            return "single iteration; no repeat prefix seen"
        end

        if pref == "rep" then
            return "REP: repeat until rcx = 0"
        end

        if pref == "repe" or pref == "repz" then
            if p.stem == "cmps" or p.stem == "scas" then
                return "REPE/REPZ: repeat while rcx ~= 0 and ZF = 1"
            end

            return "REPE/REPZ prefix seen; conditional-repeat semantics not asserted for " .. p.stem
        end

        if pref == "repne" or pref == "repnz" then
            if p.stem == "cmps" or p.stem == "scas" then
                return "REPNE/REPNZ: repeat while rcx ~= 0 and ZF = 0"
            end

            return "REPNE/REPNZ prefix seen; conditional-repeat semantics not asserted for " .. p.stem
        end

        return pref .. " prefix seen; semantics not asserted"
    end

    add(
    mk(
    "rep_string",
    1,
    STRING_LAST,
    function(w, s, e)
        local p = parseStringOp(w[e])

        -- This template is for repeated string instructions.
        -- If you also want single MOVS/CMPS/SCAS/etc., remove the next line.
        if p == nil then
            return nil
        end

        return p
    end,
    function(w, s, e, c)
        return stringOpText(c) ..
        "   // " ..
        stringPrefixText(c) ..
        "; IMPLICIT " ..
        stringImplicitRegs(c) ..
        "; " ..
        stringFlagsText(c) ..
        "; DF controls pointer update by " ..
        c.width .. " bytes" .. "; rcx decremented each iteration"
    end,
    nil,
    1
    )
    )

do
    local function classify(base, writes)
        if writes then FW[base] = set(ALL6) else NOFLAGS[base] = true end
    end
    for stem in pairs(STRING_STEMS) do
        local writes = (stem == 'cmps' or stem == 'scas')
        for suf in pairs(STRING_WIDTHS) do
            local base = stem .. suf
            classify(base, writes)
            for pref in pairs(STRING_PREFIXES) do
                classify(pref .. ' ' .. base, writes)
            end
        end
    end
end

    add(mk('push', 1, set{'push'}, function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 1 then return nil end
        local src, width = o[1], nil
        local r = ri(src)
        if r ~= nil then
            if r.kind ~= 'int' then return nil end
            width = r.w
        elseif isMem(src) then
            width = memWidth(src)
        else
            if immOf(src) == nil then return nil end
            width = 8          -- push imm8/imm32 sign-extend to 64 in long mode
        end
        if width ~= 8 and width ~= 2 then return nil end
        return {src = src, width = width}
    end,
    function(w, s, e, c)
        local val = isMem(c.src) and memTyped(c.width, c.src) or srcExprWidth(c.src)
        if val == nil then return nil end
        return string_format('u64 rsp = rsp - 0x%X; %s[rsp] = %s',
        c.width, tyOf(c.width), val) .. '   // PUSH: decrement then store'
    end, nil, 20))

    add(mk('pop', 1, set{'pop'}, function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 1 then return nil end
        local d, width = o[1], nil
        local r = ri(d)
        if r ~= nil then
            if r.kind ~= 'int' then return nil end
            width = r.w
        elseif isMem(d) then
            width = memWidth(d)
        else
            return nil
        end
        if width ~= 8 and width ~= 2 then return nil end
        return {d = d, width = width}
    end,
    function(w, s, e, c)
        local lhs = isMem(c.d) and memTyped(c.width, c.d) or dstExpr(c.d)
        if lhs == nil then return nil end
        return string_format('%s = %s[rsp]; u64 rsp = rsp + 0x%X',
        lhs, tyOf(c.width), c.width) .. '   // POP: load then increment'
    end, nil, 20))

    add(mk('jmp_plain', 1, set{'jmp'}, function(w, s, e)
        local t = trim(w[e].ops)
        if t == '' or isMem(t) then return nil end   -- call_indirect owns memory forms
        return {t = tgtText(t), reg = isReg(t)}
    end,
    function(w, s, e, c)
        if c.reg then
            return 'goto ' .. c.t .. '   // computed target; not resolved'
        end
        return 'goto ' .. c.t
    end, nil, 20))

    add(mk('mov_plain', 1, set{'mov'}, function(w, s, e)
        local o = recOps(w[e])
        if #o ~= 2 then return nil end
        local d, src = o[1], o[2]
        if isMem(d) and isMem(src) then return nil end
        local rd, rs = ri(d), ri(src)
        local width
        if rd ~= nil then width = rd.w
    elseif rs ~= nil then width = rs.w
else width = memWidth(d) or memWidth(src) or widthFromBytes(w[e].bytes) end
if width == nil then return nil end
return {d = d, s = src, width = width}
end,
function(w, s, e, c)
    local lhs = isMem(c.d) and memTyped(c.width, c.d) or dstExpr(c.d)
    local rhs = isMem(c.s) and memTyped(c.width, c.s) or typedSrc(c.s)
    rhs = gprWiden(rhs, c.d)
    if lhs == nil or rhs == nil then return nil end
    return lhs .. ' = ' .. rhs .. strideNote(c.d) .. strideNote(c.s)
end, nil, 20))

local ALU_SYM = {add = '+', sub = '-'}

add(mk('alu_plain', 1, set{'add', 'sub', 'cmp'}, function(w, s, e)
    local o = recOps(w[e])
    if #o ~= 2 then return nil end
    local d, src = o[1], o[2]
    local rd, rs = ri(d), ri(src)
    local width
    if rd ~= nil then width = rd.w
elseif rs ~= nil then width = rs.w
else width = memWidth(d) or memWidth(src) end
if width == nil then return nil end
return {d = d, s = src, m = w[e].mnem, width = width}
end,
function(w, s, e, c)
    local A = isMem(c.d) and memTyped(c.width, c.d) or typedSrc(c.d)
    local B = isMem(c.s) and memTyped(c.width, c.s) or typedSrc(c.s)
    if A == nil or B == nil then return nil end

    if c.m == 'cmp' then
        local r    = ri(c.d)
        local bits = (r and r.w or c.width) * 8
        return 'fl = flags(' .. A .. ' - ' .. B .. ')' ..
        '   // ' .. bits .. '-bit subtraction; result discarded, no operand written' ..
        '; ZF=1 if equal, CF=1 if unsigned below, SF~=OF if signed less'
    end

    local lhs = isMem(c.d) and memTyped(c.width, c.d) or dstExpr(c.d)
    if lhs == nil then return nil end
    local rhs = A .. ' ' .. ALU_SYM[c.m] .. ' ' .. B

    local r, note = ri(c.d), ''
    if r ~= nil and r.kind == 'int' and r.w < 8 then
        note = '   // truncated to ' .. (r.w * 8) .. ' bits'
    elseif isMem(c.d) then
        note = '   // memory read-modify-write; not atomic without LOCK'
    end
    return lhs .. ' = ' .. gprWiden(binop(A, ALU_SYM[c.m], B), c.d) .. note
end, nil, 20))

---------------------------------------------------------------- ordering
-- n DESCENDING, then pri ASCENDING. table.sort is not stable, so entries
-- sharing (n,pri) may reorder; give distinct pri where order matters.
table.sort(
TEMPLATES,
function(x, y)
    if x.n ~= y.n then
        return x.n > y.n
    end
    return (x.pri or 0) < (y.pri or 0)
end
)

local BY_LAST = {}
local WILDCARDS = {}

for _, T in ipairs(TEMPLATES) do
    if T.last == nil then
        WILDCARDS[#WILDCARDS + 1] = T
    else
        for mnem in pairs(T.last) do
            local list = BY_LAST[mnem]
            if list == nil then
                list = {}
                BY_LAST[mnem] = list
            end
            list[#list + 1] = T
        end
    end
end

local function tryTemplate(T, w, e)
    local s = e - T.n + 1
    if s < 1 then
        return nil
    end

    local okc, caps = pcall(T.match, w, s, e)
    if not okc or caps == nil or caps == false then
        return nil
    end

    if T.guard then
        local okg, gv = pcall(T.guard, w, s, e, caps)
        if not okg or not gv then
            return nil
        end
    end

    return caps, s, e
end

local function matchEnding(w, e)
    local mn = w[e].mnem

    local list = BY_LAST[mn]

    if list then
        for _, T in ipairs(list) do
            local caps, s, e2 = tryTemplate(T, w, e)

            if caps then
                return T, caps, s, e2
            end
        end
    end

    for _, T in ipairs(WILDCARDS) do
        local caps, s, e2 = tryTemplate(T, w, e)

        if caps then
            return T, caps, s, e2
        end
    end
end

tpl.matchEnding = matchEnding

local function shortRange(a0, a1)
    local s0 = string_format("%X", a0)
    local s1 = string_format("%X", a1)

    if #s1 < 2 then
        s1 = "0" .. s1
    end

    local common, maxc = 0, math.min(#s0, #s1)
    while common < maxc and s0:sub(common + 1, common + 1) == s1:sub(common + 1, common + 1) do
        common = common + 1
    end

    -- Start at the first differing digit, but keep at least the last two.
    local cut = math.min(common + 1, #s1 - 1)
    if cut < 1 then
        cut = 1
    end

    return s0 .. "-" .. s1:sub(cut)
end

local function explain(T, caps, w, s, e)
    local ok, body = pcall(T.emit, w, s, e, caps)
    if not ok or type(body) ~= "string" or body == "" then
        return ""
    end

    local provSquare = ""
    local provParen = ""

    for i = s, e do
        local p = w[i].prov

        if p == "B" then
            provSquare = " [B]"
            provParen = " (B)"
            break
        end
    end

    -- 1-instruction matches: no square-bracketed prefix.
    if T.n == 1 then
        return body .. provParen
    end

    local a0 = w[s].a
    local a1 = w[e].a + w[e].size - 1
    return string_format('[%s %s %dins]%s %s',
    T.id, shortRange(a0, a1), T.n, provSquare, body)
end
tpl.explain = explain

---------------------------------------------------------------- span ownership
-- Only the LAST address of a matched span carries a translated note.
local commentCache = {}
local spanMember = {} -- [memberAddress] = headAddress

local function seeText(headAddr)
    return "see " .. addrText(headAddr)
end

local function writeSee(a, headAddr, dss)
    local txt = seeText(headAddr)

    local okc, cmt = pcall(getComment, a)
    cmt = (okc and type(cmt) == "string") and cmt or ""

    local pre = commentPrefix(cmt)
    local newComment = pre .. txt .. CMT_CLOSE .. ' %s'

    local cache = commentCache[a]

    if not cache or cache.comment ~= newComment then
        pcall(setComment, a, newComment)
    end

    commentCache[a] = {
        dss = dss,
        txt = txt,
        comment = newComment
    }
end

-- Sliding window of the lines the view has shown, plus off-screen fill.
local visLines, visFirst = {}, nil

function tpl.pushVisible(rec)
    local n = #visLines

    if n > 0 then
        local prev = visLines[n]
        if prev.a + prev.size ~= rec.a then
            visLines, n = {}, 0 -- discontinuity: new pass or scroll jump
            visFirst = rec.a
        end
    else
        visFirst = rec.a
    end

    visLines[n + 1] = rec
    if #visLines > TPL_MAX * 2 then
        table.remove(visLines, 1)
    end
end

-- Build the array to match over for the CURRENT line.
-- Backfill only when the visible window is too short to hold a template.
function tpl.windowFor(rec)
    local w = {}
    local need = TPL_MAX - #visLines
    local nCand = 0

    if USE_BACKFILL and need > 0 and visFirst ~= nil then
        local pre, nc = backfill(visFirst, visLines[1] and visLines[1].dss, need)
        nCand = nc
        for i = 1, #pre do
            w[#w + 1] = pre[i]
        end
    end

    for i = 1, #visLines do
        w[#w + 1] = visLines[i]
    end

    return w, nCand
end

function tpl.resetAll()
    tpl.reset()
    visLines, visFirst = {}, nil
    claimed = {}
    commentCache = {}
    spanMember = {}
end

-- Scan an explicit range and print one explainer per matched span.
-- Nothing here touches the view or setComment.
function tpl.scanRange(a0, a1, outFile)
    if type(a0) == "string" then
        a0 = getAddress(a0)
    end
    if type(a1) == "string" then
        a1 = getAddress(a1)
    end

    if type(a0) ~= "number" or type(a1) ~= "number" or a1 <= a0 then
        print("scanRange: need start < end")
        return
    end

    local w, a = {}, a0
    while a < a1 do
        local r = decodeAt(a)
        if r == nil then
            break
        end
        w[#w + 1] = r
        a = a + r.size
    end

    local fh
    if outFile then
        fh = io.open(outFile, "w")
    end

    local function emit(s)
        if fh then fh:write(s, '\n') else print(s) end
    end

    local i, n = #w, 0
    while i >= 1 do
        local T, caps, s, e = matchEnding(w, i)

        if T then
            local ok, body = pcall(T.emit, w, s, e, caps)
            if ok and type(body) == "string" and body ~= "" then
                emit(string_format("%s  %-12s %s", shortRange(w[s].a, w[e].a + w[e].size - 1), T.id, body))
                n = n + 1
            end
            i = s - 1 -- consume backwards, maximal match
        else
            i = i - 1
        end
    end

    if fh then
        fh:close()
        print("scanRange: wrote " .. outFile)
    end

    print(string_format("scanRange: %d instructions, %d spans", #w, n))
end

local function f(sender, address, LastDisassembleData, result, description)
    if sender == nil or not sender.syntaxHighlighting then
        return result, description
    end

    local pid = getOpenedProcessID()

    if pid ~= procID then
        procID = pid
        tpl.resetAll()
    end

    local KEEP_CE_DESCRIPTION = false   -- true → "description || translation"

    local txt = (LastDisassembleData and LastDisassembleData.description) or description or ""

    local okSplit, _, inst, bs = pcall(splitDisassembledString_fixDblMinus, result)

    if okSplit and type(inst) == "string" then
        local mnem = trim(LastDisassembleData.opcode or ""):lower()
        mnem = mnem:gsub('^rex%.[wrxb]+%s+', ''):gsub('^rex%s+', '')
        local opsRaw = LastDisassembleData.parameters or ""
        local sz = nil

        local sizeCandidates = {
            LastDisassembleData.size,
            LastDisassembleData.Size,
            LastDisassembleData.instructionSize,
            LastDisassembleData.InstructionSize,
            LastDisassembleData.length,
            LastDisassembleData.Length
        }

        for i = 1, #sizeCandidates do
            local v = sizeCandidates[i]
            if type(v) == "number" and v > 0 and v <= 15 then
                sz = v
                break
            end
        end

        if sz == nil then
            local b = LastDisassembleData.bytes or LastDisassembleData.Bytes
            if type(b) == "string" then
                sz = sizeFromBytes(b)
            end
        end

        if mnem == "" or opsRaw == "" or sz == nil then
            local okSplit2, _, inst2, bs2 = pcall(splitDisassembledString_fixDblMinus, result)
            if bs == nil then bs = bs2 end
            if okSplit2 and type(inst2) == "string" then
                if mnem == "" then
                    mnem = (inst2:match("^%s*(%S+)") or ""):lower()
                end

                if opsRaw == "" then
                    opsRaw = inst2:match("^%s*%S+%s*(.*)$") or ""
                end

                if sz == nil then
                    sz = sizeFromBytes(bs2)
                end
            end
        end

        if sz == nil then
            local ok2, s2 = pcall(getInstructionSize, address)
            if ok2 and type(s2) == "number" and s2 > 0 then
                sz = s2
            end
        end

        if sz ~= nil and mnem ~= "" then
            local ops = (opsRaw:gsub("{%a+}", ""))

            local rec = {
                a = address,
                size = sz,
                dss = result,
                prov = "V",
                mnem = mnem,
                ops = ops,
                bytes=bs
            }

            rec.o = splitOps(ops)

            -- Push first, so member repaints do not break window continuity.
            tpl.pushVisible(rec)

            local skipMatch = false
            local memberHead = spanMember[address]

            if memberHead ~= nil then
                local cache = commentCache[address]

                if cache and cache.dss == result then
                    txt = seeText(memberHead)
                    skipMatch = true
                else
                    spanMember[address] = nil
                end
            end

            if not skipMatch then
                local w = tpl.windowFor(rec)
                local T, caps, s, e = tpl.matchEnding(w, #w)

                if T then
                    local note = tpl.explain(T, caps, w, s, e)

                    if note ~= '' then
                        if KEEP_CE_DESCRIPTION then
                            txt = txt .. ' || ' .. note
                        else
                            txt = note
                        end

                        if T.n > 1 then
                            local headAddr = w[e].a

                            for j = s, e - 1 do
                                local a = w[j].a
                                spanMember[a] = headAddr
                                writeSee(a, headAddr, w[j].dss)
                            end
                        elseif T.id == "jcc_alone" and caps.srcIdx ~= nil and caps.srcIdx < e then
                            local srcAddr = w[caps.srcIdx].a
                            if spanMember[srcAddr] == nil then
                                spanMember[srcAddr] = address
                                writeSee(srcAddr, address, w[caps.srcIdx].dss)
                            end
                        end
                    end
                end
            end
        end
    end

    local cache = commentCache[address]

    if USE_COMMENT_CACHE and cache and cache.dss == result and cache.txt == txt then
        return result, description
    end

    local okc, cmt = pcall(getComment, address)
    cmt = (okc and type(cmt) == "string") and cmt or ""

    local pre = commentPrefix(cmt)
    local newComment = pre .. txt .. CMT_CLOSE .. ' %s'

    if not cache or cache.comment ~= newComment then
        pcall(setComment, address, newComment)
    end

    commentCache[address] = {
        dss = result,
        txt = txt,
        comment = newComment
    }

    return result, description
end

local visDis = getVisibleDisassembler()
if visDis ~= nil then
    visDis.OnPostDisassemble = f
end