## extended_functions.lua

This file contains functions that expand upon existing ones and ports from other code:

* **enumModuleSymbols()**

This function returns a Lua table of tables containing:

```
[ Address: decimal address of the symbol ]
[ HexAddress: hexadecimal address of the symbol ]
[ Name: symbol name ]
[ ModuleName ]
[ Size ]
[ EndAddress: decimal address of the last byte of the symbol ]
[ EndHexAddress: hexadecimal address of the last byte of the symbol ]
```

* **table_filter(t,f)**

This function is a port of Javascript's `Array.prototype.filter()`

Example script:

```
local s=enumModuleSymbols()
local function filt (v,k,t)
	local la,lb=string.find(v.Name,'open')
	return la~=nil
end

local tf=table_filter(s,filt) -- contains all entries that satisfy the condition(s)
```

* **table_map(t,f)**

This function is a port of Javascript's `Array.prototype.map()`

Example script:

```
local function mapf (v,k,t)
	return v[1]
end

local tm=table_map({{6,9},{60,90}},mapf) -- contains map
```

* **full_internal(v, maxDepth --[[Optional]] )**

This probes a Cheat Engine internal object to it's full depth (e.g. **v**=GetMemoryViewForm()), and returns a table which can be filtered.

* **maxDepth**:  if <=0 or nil full depth, else e.g. if 1 will probe until a.b but not a.b.c

This function returns a Lua table containing:

```
[ value: value of property or a table containing "__get/set" functions ]
[ path: path to data ]
[ type: "Value ([0/1/2/…])/Property/Component/Control/Method (Function)" ]
```

Example script:

```
local m=full_internal(GetMemoryViewForm())
local function filt (v,k,t)
      local val=v.value
      if type(val)=='string' then
	local la,lb=string.find(val,'memory page')
	return la~=nil
      else
        return false
      end
end

local tf=table_filter(m,filt) -- contains all entries that satisfy the condition(s)
tprint(tf,<0 (optional, full depth)>,[[<file path (optional)>]])
```

Script to break on file creation code:

```
local s=enumModuleSymbols()

local wf={
    "CreateFile2",
    "CreateFile2FromAppW",
    "CreateFileA",
    "CreateFileFromAppW",
    "CreateFileTransactedA",
    "CreateFileTransactedW",
    "CreateFileW",
    "CreateIoCompletionPort",
    "GetTempFileName",
    "GetTempFileNameA",
    "GetTempFileNameW",
    "LZInit",
    "LZOpenFileA",
    "LZOpenFileW",
    "OpenFile",
    "TxfLogCreateFileReadContext",
    "basic_filebuf",
    "basic_ofstream",
    "basic_fstream",
    "open"
}

local function filt (v,k,t)
	local mtc=false
	for i=1, #wf do
		local wfi=wf[i]
		local la,lb=string.find(v.Name,wfi)
		if la~=nil then
			return true
		end
	end
	return false
end

wfm={} -- GLOBAL!
wfm.hits={}
wfm.table=table_filter(s,filt)
wfm.set= function (i,z)
	os.remove("...") -- file path to created file
	local bpl=debug_getBreakpointList()
	if bpl~=nil then
		for i=1, #bpl do
			debug_removeBreakpoint(bpl[i])
		end
	end
	
	local tz=#wfm.table
	if i>tz then 
		print('i > #wfm.table ('..tz..')')
		return
	end
	for j=i, math.min(i+z-1,tz) do
		debug_setBreakpoint(wfm.table[j].Address, 1, bptExecute, bpmDebugRegister, function()
			local wjn=wfm.table[j].Name
			local wjnh=wfm.hits[wjn]
			if  wjnh==nil then
				print(wjn..' hit!')
				wfm.hits[wjn]=1
			else
				wfm.hits[wjn]=wjnh+1
			end
		end)
	end
end

wfm.set(1+4*(0),4) -- increment number in bracket; After executing the whole code once, only execute this line with incremented number
```

## Set_window_content.lua

Currently: Automatically populates the "From" and "To" addresses in the "Memory viewer > Search > Find assembly code" and "File > Save disassembled output" windows with the first and last address of the process that Cheat Engine is attached to. It also shows the debug toolbar in the Memory Viewer by default.

## Hex annotate.html

Webpage that lets you highlight hex to help you to present the structures in data. You can save your annotations to a .json file.

You can hover over hex with the mouse and hold the Ctrl/Alt keys to change the `From`/`To` values of the last entry in the annotations table.

## traceCount monitor.html

Webpage that allows you to load output from traceCount.lua (`printHits(1,…)`; output showing executed instructions in the order they were executed); adds checkboxes for easier tracking of relevant registers and memory addresses (will toggle all checkboxes after the one inputted to). Each line has a text box for making notes. The 'Memory accesses index' section has links to all relevant line for each memory address.

## tprint.lua

Allows you to print whole lua tables, and variables (even of "userdata" type). Credit to ripter.

* **tprint( tbl,  max_depth --[[Optional]], pth  --[[Optional]] )**
	* **tbl**:  the variable to print
    * **max_depth**:  if <=0 or nil full depth, else e.g. if 1 will print a.b but not a.b.c
	* **pth**:  the path to a file in which to dump the data instead of printing to the console
   OR
* **tprint( tbl, pth  --[[(string)]], max_depth --[[Optional, number or nil/undefined]] )**

## maxScan.lua

Change the "Memory Scan Options" to search over the maximum area by default.

## ghidraLike.lua

This file enumerates the **function start addresses** of a loaded Windows module
(PE32 / PE32+) from inside Cheat Engine, **without disassembling anything**.

Instead of decoding instructions it harvests addresses from places the compiler
or the linker has already admitted are code — the x64 exception directory
(`.pdata`), the CFG call-target table, the export table, TLS callbacks, CRT
initialisers, the entry point, `E8` call byte patterns, alignment-padding
boundaries, code pointers lying in data sections, and the slots of every RTTI
vftable. Each harvested address is a **candidate**.

**The single inclusion rule.** A candidate is kept if, and only if, it falls
inside an *executable* section of the module being probed. Nothing is decoded
to confirm it, and nothing is later deleted. Candidates that happen to sit
inside another function's `.pdata` body are still kept, but flagged
`status = 'nested'` so you can filter them out at presentation time.
See [PE Exception Directory](https://mzrst.com/puppy/docs/features/data-directories/exception/)
for the 12-byte `RUNTIME_FUNCTION` layout that source S1 relies on.

Suggested usage:
```
--UNCOMMENT EACH LINE!
--ghidraLike.probe()
--ghidraLike.html([[C:\Users\User\Documents\classes_rtti.html]])
--ghidraLike.rtticsv([[C:\Users\User\Documents\rtti.csv]])
--ghidraLike.csv([[C:\Users\User\Documents\funcs.csv]])
--ghidraLike.namecsv([[C:\Users\User\Documents\funcs.csv]])
--ghidraLike.loadNames([[C:\Users\User\Documents\names.csv]])
```

### Methods on (ghidraLike.…):

* **probe()**
	Runs the whole scan. Takes **no arguments** — it uses Cheat Engine's `process`
	global as the module to probe.
	
	Returns `nil` **always**: on success, on failure, and on "already running"
	alike, because the work is asynchronous. Poll for the console summary rather
	than for a return value.
	
	Side effects, in order:
	
	1. Opens a non-modal progress form (title `ghidraLike - <module>`) whose label
	   auto-resizes; it shows `<phase>` during structural passes and
	   `<done> / <total> <unit> (<n>%)` during byte sweeps, with thousands
	   separators.
	2. Prints the resolved executable ranges, the per-source harvest counts, and a
	   final line.
	3. Populates the internal result store that `csv()`, `rtticsv()` and `html()`
	   read.
	
	**Console output** (LUA Engine):
	
	```
	exec[1 .text       140001000-140A33FFF (10.2 MB) via characteristics
	game.exe  executable total 10.2 MB (1 section(s), source: section table)
	S1 pdata records: 41233
	S2/S3 sweep done  candidates so far: 58104
	S5 exports: 0
	S6 tls: 2
	S7 crt: 41
	S8 data ptrs: 3310
	S9 rvas: 12
	S11 cfg: 0
	RTTI: cols=1842  vtables=2107  funcToClass=9931  hierarchies=1842
	Done!
	```
	
	Failure / early-exit lines:
	
	| Printed text | Cause |
	|---|---|
	| `ghidraLike: pass a module name (e.g. "game.exe") or open a process first` | `process` was `nil` |
	| `ghidraLike already running` | A previous coroutine had not finished |
	| `ghidraLike failed: <message>` | Anything raised inside the coroutine; the message is built from the **dead coroutine's** traceback, so it names the real culprit rather than the timer callback |
	| `  WARNING: resolved by page protection - if the image is still being decrypted, re-run after the game has fully started.` | The section table was unusable, so ranges came from `enumMemoryRegions()` |
	| `RTTI: no Complete Object Locators found (built with /GR-, stripped, or an Itanium-ABI/MinGW module).` | No COLs survived; vtable and hierarchy passes are skipped entirely |
	
	`exec[n]`'s trailing `via` field is one of `characteristics`, `section table`
	or `OS page protection` — the last meaning the section headers lied or were
	stripped.
	
	N.B. There is **no `S4` or `S10` print**: S4 (entry point) returns nothing to
	count, and S10 does not exist. The `dynamic` source tag is declared and ranked
	(HIGH) but nothing in this revision ever proposes it.

	Example script:
	
	```lua
	ghidraLike.probe()
	-- wait for "Done!" in the LUA Engine, *then*:
	ghidraLike.csv([[C:\temp\funcs.csv]])
	```

* **csv( path )**
  
	* **path**: is a (full path to a) file name (use [[…]] quotes), where the html file will be.

	Writes the whole result set as **one row per function**, RFC-4180 escaped
	(fields containing `"`, `,`, CR or LF are quoted, embedded quotes doubled).
	Requires a completed `probe()`.
	
	Header row:
	
	```
	start,end,size,directCallSites,status,confidence,sources,kind,fromPdata,class
	```
	
	| Column | Content |
	|---|---|
	| `start` | `<module>+<HEX offset>` of the first byte. If the function *is* the image base, just the bare hex. |
	| `end` | `<module>+<HEX offset>` of the **last** byte (inclusive), i.e. the exclusive extent end minus one. |
	| `size` | Decimal byte count of the extent. |
	| `directCallSites` | Decimal count of **distinct `E8` sites** targeting this address — a hotness signal, not a call count. |
	| `status` | `authoritative` (confidence ≥ HIGH), `nested` (weak candidate inside a `.pdata` body), or `included` (everything else kept). |
	| `confidence` | One of `SPECULATIVE`, `WEAK`, `STRONG`, `HIGH`, `AUTHORITATIVE`. |
	| `sources` | Pipe-joined list of every source tag that proposed this address, in canonical order (see below). |
	| `kind` | Human label; **first match wins** in the precedence order below. |
	| `fromPdata` | The literal strings `true` / `false` — `true` means the extent came from a real `.pdata` `EndAddress` rather than being guessed. |
	| `class` | **Demangled** RTTI class name if this address is a known vtable slot, else empty. |
	
	Addresses are module-relative strings; `size`, `directCallSites` and
	`confidence` are decimal.
	
	Console output: `wrote <path> (<n> rows)`, or `cannot open <path>` if `io.open`
	failed.

* **rtticsv( path )**
  
	* **path**: is a (full path to a) file name (use [[…]] quotes), where the html file will be.

	Writes the class map as **one row per vftable**, *not* one row per class.
	A class with virtual bases, or one reached through adjustor thunks, owns
	several COLs, so the same class name legitimately repeats across rows.
	Deduplicate on `class` only when you want the *set* of types.
	
	Header row:
	
	```
	vftable,col,kind,class,bases
	```
	
	| Column | Content |
	|---|---|
	| `vftable` | `<module>+<HEX>` of the table's first slot. |
	| `col` | `<module>+<HEX>` of the Complete Object Locator that owns it. |
	| `kind` | The **RTTI type kind**: `class`, `struct`, `enum`, `union`, or `?`. ⚠ This is *not* the same thing as `csv()`'s `kind` column. |
	| `class` | Demangled class name. |
	| `bases` | Pipe-joined demangled direct-base names; empty for a root class. |
	
	Rows are emitted in **ascending vftable address** order (the store is keyed by
	slot address, so without an explicit sort the order would be arbitrary).
	
	Console output: `wrote <path> (<n> rows)` or `cannot open <path>`.
	
	N.B. The invariant worth remembering: subtract one pointer size (8 on x64) from
	a reported `vftable` address and you must land on its `col`.

* **sections( module  --[[Optional]] )**
	* **module**: Dumps the PE section table to the console. **Re-parses the headers itself**, so it does *not* require a completed `probe()` — reach for this first when a scan looks wrong, because it tells you whether the section table lies and therefore whether the OS-page-protection fallback is about to kick in.

	`module` defaults to Cheat Engine's `process` global. Pass a string such as
	`"game.exe"` or `"shader.dll"` to inspect a different module.

* **html(path)**
	Writes a **self-contained** HTML file showing the RTTI class hierarchies. Requires a completed `probe()`.
	* **path**: is a (full path to a) file name (use [[…]] quotes), where the html file will be.

* **namecsv(path)**
  * **path**: is a (full path to a) file name (use [[…]] quotes), where a csv will be saved for an probed exe containing named addresses relative to the executable base.

  Possible types in brackets at the end of the description:
    | Type | Hex jump |
	| :--- | :---: |
	| Class | ✔ |
	| struct | ✔ |
	| enum | ✔ |
	| union | ✔ |
	| Type [fallback] | ✔ |
	| COL | ✔ |
	| vfTable | ✔ |
	| vtable method | 🗙 |
	| export | 🗙 |
	| TLS callback | 🗙 |
	| global constructor | 🗙 |
	| entry point | 🗙 |

* **loadNames(path)**
	* **path**: is a (full path to a) file name (use [[…]] quotes), that was saved by `.namecsv(…)`, that will be loaded and its data shown in the disassembler's comments.
   A button is below "Memory Viewer > View > Enumerate DLL's and Symbols", called "ghidraLike names" and clicking it a file selection window to load the names file, or a searchable and clickable list of the offsets. 

* **nameAt(a)**
	* **a**: is a numeric address, and if it has a name that was found when the executable was probed, it will return that name.

* **endWindow()**
	Tears everything down: destroys the timer and the progress form, drops the
	coroutine, and clears the large structures (`roots`, `callers`, the `.pdata`
	arrays, the COL table), then asks the collector to hand freed tables back.
	It is the single exit point for both success and failure inside `probe()`.

	**⚠ Calling it destroys the data that `csv()`, `rtticsv()` and `html()` read.**
Call it *after* you have exported, not before.

## opcode_inj.lua

**N.B.** When the code injection is successful: the extension will show the memory browser at the injection point; if there was no found address, then it won't. If there is a syntax error with the injection script, the extension will print it in the LUA Engine.

* **inject(script_ref, inj_name, newmem_name, newmem_size, vars, inj_script, pattern, aobs, lookahead_n, parts, module_names)**

  * **vars**: A table in the extension's global scope that can hold any data or functions with any name (key) you like, but the extension adds or expects data with the following keys, so check this list to avoid a clash:

```
[ post[…]: use numeric indexes here to run functions assigned to them to run before the "${…}/$%s{…}" syntax is first processed. You can write a whole list of instructions as one token (see example script below!) (set by user) ]

[ instruction_size: the size of the found instruction in bytes (decimal) (set by extension) ]
[ address_string: a string representing the address of the found instruction, usually "module.…+offset" (set by extension) ]
[ jmp_size: size of the jmp instruction, placed at the location of the found instruction, that diverts the code to your injected code in bytes (decimal) (set by extension) ]
[ post_jmp: assembler text to be inserted after the injected jmp to avoid undesired instructions appearing (set by extension) ]
[ overwritten: if the jmp instruction overwrites other instructions, this will replace them after your injected code (set by extension) ]
[ nops: number of nops required to keep the execution flow the same after injection (set by extension)]
[ overlap: number of instructions overwritten by jmp (set by extension) ]
[ ['lookaheads'](['offsets']/['instructions']/['bytes']/['sizes']): data ahead of the found instruction, to help with nops and overwites to help keep the execution flow the same (set by extension) ]
[ nopped_instruction: instruction nopped by the method 'disable_nop(…)' (set by extension) ]
[ og_instruction: the found instruction (at injection point) (set by extension) ]
[ og_instruction_bytes: the bytes of the found instruction (at injection point) (set by extension) ]
[ og_bytes_dec: byte decimal table of matched instruction (set by extension) ]
[ og_hex: byte hex table of matched instruction (set by extension) ]
[ address_dec: address of found instruction in decimal (set by extension) ]
[ unregsy_txt: text containing code to unregister all symbols registered by the cheat table (set by extension) ]
[ deallc_txt: text containing code to dealloc all memory allocated by the cheat table (set by extension) ]
[ instruction_jmp: the instruction of the jmp that redirects execution flow towards the injected code (set by extension) ]
[ all_og_bytes: bytes of all orginal instructions, pre-injection (set by extension) ]
[ nop_text: text containing number of nop instructions required to keep the execution flow the same after injection (set by extension) ]

[ THE BELOW ARE THE SAME AS THE ARGUMENTS FOR ".inject(…)": ]
[ inj_script ]
[ script_ref ]
[ inj_name ]
[ inj_script ]
[ pattern ]
[ aobs ]
[ lookahead_n ]
[ parts ]
[ module_names ]
[ newmem_name ]
[ newmem_size ]

If you assign a function on vars (see example below): when there is a corresponding token in your script e.g. "${func_1}(7,8)", the extension will run the function with the specified arguments but as strings. So convert these stringified arguments to whatever type you need. If your function is "$%d{func_1}(7,8)", you must return a number from your function. 

N.B. Functions assigned on vars are run for every token, whereas functions on "vars['post']" are run only once. Therefore, it's better to assign constants with functions on "vars['post']".

```
  * **script_ref**: name to give the script so that it recognises a specific cheat table
  * **inj_name**: name to the injection point
  * **newmem_name**: name to give to the memory that stores the injected (redirected to) code
  * **newmem_size**: size of the memory that stores the injected (redirected to) code (STRING!: "${newmem_size}" or "$%s{newmem_size}"; INTEGER!: "$%d{newmem_size}")
  * **vars**: put data that you want to be accessible using the ```${…}/$%s{…}``` syntax here
  * **inj_script**: like Cheat engine's auto-assembler script, but it can also access the top level keys of the 'vars' table using the syntax e.g. ```${key} OR $%s{key}``` for a string value in `vars[key]` (see LUA pattern notation: %s, %d, etc.). Note that ```${…}``` is the same as ```$%s{…}```, because string is the most comnon type.
  * **pattern**: a LUA string with a pattern that instructions are checked against for matches. Ignored if **aobs** is a number or string.
  * **aobs**: a table or, table of tables, that contain `{'aob string', search from (string + this number), until (string + this number) }`; or a number or string denoting the address of the injection point. 
  * **lookahead_n**: at least this many bytes worth of instructions will be stored, ahead of the found instruction.
  * **parts**: a table or, table of tables, that contain `{ a substring from your pattern , nth occurrence of this substring will be matched , name given to this part }`
  * **module_names**: a table or, table of tables: match only addresses with address strings (usually containing module name) that contain one of these strings.
  
* **disable(script_ref)**

Example script:

```
{$lua}
if syntaxcheck then return end
local vars={}
--OPTIONAL (Add as named element of 'vars' table to use in '${...}' notation)
local suffix='_5'
vars.varis_1_n='mult'..suffix

local m1=1 -- mean
local r1=0 -- range

vars.varis_1_d='dd (float)'..m1..'\ndd (float)'..r1
vars.varis_1_size=8   --(u +0, r +4, 0.5 +8, 1+C)

local parts={{'[^%]]+',1,'localAddress'},{'%d+',1,'xreg_n'},{'xmm%d+',1,'x_reg'},{'mov.+',1,'mov_op'}}
local module_names='PES2021.exe'
vars.post={}

vars.post[1]=function() --gives names "xmm~1" to "xmm~15" to all registers that are not 'x_reg'
 local xn=tonumber(vars.xreg_n)
 local c=1
 for i=0,15 do
  if xn~=i then
   vars['xmm~'..c]='xmm'..i
   c=c+1
  end
 end
 return vars --IMPORTANT!
end

-- token functions (below) run after ['post'] functions
vars['push_xmm']=function(...) -- n, as all arguments used for token functions, is necessarily a string!
  local n = select('#', ...) -- number of args
  local s=16*n
  local t={}
  local p=string.format('sub rsp, %X',s)
  table.insert(t,p)
  local args = {...}
  for _, v in pairs(args) do
      s=s-16
      local r=vars['xmm~'..v]
      if v=='0' then
	     r=vars['x_reg']
      end
      p=string.format('movdqu [rsp+%X],%s',s,r)
      table.insert(t,p)
  end
  return table.concat(t,'\n')
end

vars['pop_xmm']=function(...) -- n, as all arguments used for token functions, is necessarily a string!
  local n = select('#', ...) -- number of args
  local s=16*n
  local s_og=s
  local t={}
  local args = {...}
  local p=''
  for _, v in pairs(args) do
      s=s-16
      local r=vars['xmm~'..v]
      if v=='0' then
      	r=vars['x_reg']
      end
      p=string.format('movdqu %s,[rsp+%X]',r,s)
      table.insert(t,p)
  end
  p=string.format('add rsp, %X',s_og)
  table.insert(t,p)
  return table.concat(t,'\n')
end

vars['stack_push']=function(n) -- n, as all arguments used for token functions, is necessarily a string!
		return 'sub rsp, ' .. n
end

vars['stack_pop']=function(n) -- n, as all arguments used for token functions, is necessarily a string!
		return 'add rsp, ' .. n
end

--COMPULSORY
local newmem_name='newmem'..suffix
local newmem_size='$1000'
local script_ref='Animation_speed' --  opcode_inj[vars.script_ref] stores vars
local inj_name='INJECT'..suffix
local pattern='^%s*movss%s*%[[^%]]+%]%s*,%s*xmm%d+'
local aobs={'48 8B 40 10 F3 0F 11 48 44',0,16}
local lookahead_n=32

local inj_script=[[
  define(${inj_name},${address_string})
  registersymbol(${inj_name})
  alloc(${newmem_name}, ${newmem_size}, ${inj_name})

  alloc(${varis_1_n}, $%d{varis_1_size}, ${inj_name})
  registersymbol(${varis_1_n})
  ${varis_1_n}:
  ${varis_1_d}

  label(code)
  label(return)

  ${newmem_name}:
  code:
    push rcx
    push rbx
    push rax

    mov rax,[7FFE0014] //Windows internal clock
    mov rbx,rax
    shl rbx,6
    mov rcx,rax
    shl rcx,18
    imul rcx,rbx
    imul rcx,rax
    shr rcx,20 //ecx has the number
    ${push_xmm}(1,2,3,4,5)
    ${push_xmm}(0)


    cvtsi2ss ${x_reg}, rcx
    cvtss2sd ${x_reg}, ${x_reg}

    ${stack_push}(8)
        mov [rsp],FFE00000
        mov [rsp+4],41EFFFFF //move max_float into stack
        divsd ${x_reg}, [rsp] //div by max float (in double precision)
    ${stack_pop}(8)

    cvtsd2ss ${x_reg}, ${x_reg} //random float in ${x_reg}

    cvtss2si ecx, ${x_reg}  //b as int
    cvtsi2ss  ${xmm~5}, ecx // b

    ${stack_push}(10)
        mov [rsp], C0000000 //-2
        mov [rsp+4], 3F800000 //1
        mov [rsp+8], 40000000 //2
        mov [rsp+C], 3F3504F3 //sqHalf

        movss ${xmm~1},  [rsp+C] //sqHalf
        movss ${xmm~2}, [rsp] //-2
        movss ${xmm~3}, [rsp+4] //1
        movss ${xmm~4}, [rsp+8] //2

        mulss ${xmm~4}, ${xmm~5} //x~4=b*2
        subss ${xmm~3}, ${xmm~4} // x~3=1-b*2
        mulss ${xmm~1}, ${xmm~3} // x~1 = ( sqHalf* (1-b*2) )
        mulss ${xmm~2}, ${xmm~5} //x~2 = -2*b
        mulss ${xmm~2}, ${x_reg} // x~2=(-2*b)*x
        addss ${xmm~2}, ${xmm~5}//x~2=(-2*b*x)+b
        addss ${xmm~2}, ${x_reg} // x~2=(-2*b*x)+b+x
        sqrtss ${xmm~2}, ${xmm~2} // // x~2=sqrt(-2*b*x+b+x)
        mulss  ${xmm~1},${xmm~2} // x~1 = ( sqHalf* (1-b*2) )*sqrt(-2*b*x+b+x)
        addss ${xmm~1}, ${xmm~5} //  x~1 = b+ ( sqHalf* (1-b*2) )*sqrt(-2*b*x+b+x) || FINAL!
    ${stack_pop}(10)

    movss  ${xmm~4},  [${varis_1_n}+4]
    movss  ${xmm~3},  [${varis_1_n}] //u
    subss  ${xmm~3},  ${xmm~4}
    mulss  ${xmm~4},  ${xmm~1} //mul by adj_x
    addss  ${xmm~4},  ${xmm~4}
    addss  ${xmm~4},  ${xmm~3} //FINAL MULT in x~4 ! //The random number between 0 and 1, which is the x-axis, then run it though a function which will transform it from linear (y=x) to a line that pushes everything closer to the mean (y closer to 0.5 for any x). Then adjusments to shift the mean and range (from: 0.5 and 0 to 1, respectively) to what you set. I call this the Square root distribution.

    ${pop_xmm}(0)
	mulss ${x_reg},${xmm~4}
    ${pop_xmm}(1,2,3,4,5)
    pop rax
    pop rbx
    pop rcx
    ${og_instruction}

    ${overwritten}
    jmp return

  ${inj_name}:
  jmp ${newmem_name}
  ${post_jmp}
  return:
]]

[ENABLE]
opcode_inj.inject(script_ref,inj_name,newmem_name,newmem_size,vars,inj_script,pattern,aobs,lookahead_n,parts,module_names)

[DISABLE]
opcode_inj.disable(script_ref)
opcode_inj[script_ref]=nil
```

* **nop(script_ref, inj_name, vars, pattern, aobs, module_names)** & **disable_nop(script_ref)**

Example script:

```
{$lua}
if syntaxcheck then return end
local vars={}
--OPTIONAL
local suffix='_la'
local module_names='PES2021.exe'

--COMPULSORY
local script_ref='Left_arm' --  opcode_inj[vars.script_ref] stores vars
local inj_name='INJECT'..suffix
local pattern='^%s*mov.+%s*xmm%d+,%s*%[[^%]]+%]'
local aobs={'48 89 44 24 20 C7 44 24 28 FF FF FF FF 89 44 24 2C',-24,0}

[ENABLE]
opcode_inj.nop(script_ref,inj_name,vars,pattern,aobs,module_names)
[DISABLE]
opcode_inj.disable_nop(script_ref)
opcode_inj[script_ref]=nil
```

* **dump(ref)**

**ref**: dump all the data stored at `opcode_inj[ref]` a.k.a. `opcode_inj[vars.script_ref]` go to the LUA engine to see the dump.

N.B. To add a batch script for addresses with similar instructions, see the below example (for `movzx register,byte ptr[…]` instructions):
```
local function dealloc(name)
  local scrp=string.format('dealloc(%s)\nunregistersymbol(%s)',name,name)
  autoAssemble(scrp)
end

local function alloc(name,size,module_name,val)
  dealloc(name)
  local scrp=''
  if module_name==nil or module_name=='' then
      scrp=string.format('alloc(%s,%d)\nregistersymbol(%s)',name,size,name)
  else
      scrp=string.format('alloc(%s,%d,%s)\nregistersymbol(%s)',name,size,module_name,name)
  end
  if val~=nil then
     scrp=scrp..string.format('\n%s:\n%s',name,val)
  end
  autoAssemble(scrp)
  return getAddress(name)
end

local ads={0xDEADBEEF,0xDEADBEED} --Address list to mod
local al = getAddressList()

local templ={} -- Separate string parts to avoid clashes with escaped characters in string.format

templ[1]=[[{$lua}
if syntaxcheck then return end
local vars={}
local module_names=''
--OPTIONAL (Add as named element of 'vars' table to use in '${...}' notation)
local suffix='_batch'..%d --[1]
local parts={}

vars.post={}]]

templ[2]=[[vars.post[1]=function() -- get reg
	local ogi=vars['og_instruction'] --og instruction
	vars['reg']=string.match(ogi,'^%s*mov.*%s+([^,]+)%s*,')
	vars['mov']=string.match(ogi,'^%s*(mov.*)%s+[^,]+%s*,')
	return vars --IMPORTANT!
end

--COMPULSORY
local newmem_name='newmem'..suffix
local newmem_size='$1000'
local script_ref=suffix --  opcode_inj[vars.script_ref] stores vars
local inj_name='INJECT'..suffix
local pattern='']]

templ[3]=[[local aobs=0x%X --Address [2]
local lookahead_n=32

local inj_script=%s //[3]

define(${inj_name},${address_string})
    registersymbol(${inj_name})
    alloc(${newmem_name}, ${newmem_size}, ${inj_name})

	label(code)
	label(return)

	${newmem_name}:
	code:
	${mov} ${reg}, byte ptr[modVal]
	${overwritten}
    jmp return

	${inj_name}:
	  jmp ${newmem_name}
	  ${post_jmp}
	return:

%s --[4]

[ENABLE]
opcode_inj.inject(script_ref,inj_name,newmem_name,newmem_size,vars,inj_script,pattern,aobs,lookahead_n,parts,module_names)

[DISABLE]
opcode_inj.disable(script_ref)
opcode_inj[script_ref]=nil
]]

for i=0,#ads do
  local rec = al.createMemoryRecord()
  if i>0 then
	local ad=ads[i]
	local typeAd=type(ad)
	if typeAd=='string' then
		ad=getAddress(ad)
	end
	local desc='template'..i
	rec.setDescription(desc)
	rec.Type=11
	local sout={'',templ[2],''}
	sout[1]=string.format(templ[1],i)
	sout[3]=string.format(templ[3],ad,'[[',']]')
	rec.script=table.concat(sout,'\n')
  else --create 'modVal'
	local desc='modVal'
	rec.setDescription(desc)
	local adrs=alloc(desc,1,'example.exe','db A')
    	rec.Address=adrs
	rec.Type=vtByte
  end
end
```

## logpoint.lua

#### Log specified registers at a breakpoint. Useful for shared instructions.

To use: place the the file into your autorun folder, open the LUA Engine and type in 'logpoint.' (without quotes), and then it will show you the methods listed below: 

### Methods on (logpoint.…): 

* **attach( { a, c, bpt --[[Optional]] }, {…}, … )** -> Takes a series of tables, one for each address.

**a** is an address(in string or number form, use '0x…' for addresses in hexadecimal) of an instruction that when that instruction is executed, the breakpoint will hit, *or* a table with: {address, onWrite}; where if **onWrite**==true, the breakpoint will hit if **address** is written to, and otherwise the breakpoint will hit when the **address** is accessed.

**c** is a string or table of strings specifying what to log (could be a (sub-)register or e.g. register*y+x or, XMM0-15 or FP0-7, or any of those surrounded by square brackets to indicate a pointer (to specifiy the byte range you wish to log use `[…](b,f)` syntax {e.g. `[RSP](0,7)` will log 8 bytes: RSP to RSP+7; you can also do something like `[RDX](0,R8-1)` to read function argument pointers}, to be specific for this log. If you do not do either of these, it will default to logging 1 byte.), depending on whether you're using x64 or x86. Use "0x…", again, for hex offsets e.g. "RAX+0xC". Sub-registers are also available (the variable names defined below "-- EXTRA SUB-REGISTERS AVAILABLE:", in the code). N.B. This argument is only optional when argument **a** is a table.

***To log values in functions and the return values of these:***

If **c** is a table and:

 * **c**[3] is a number: **c**[3] represents the offset from RSP (RSP+**c**[3]) that will be read to get return address, this value (`s`) defaults to 0.

 * ( **c**[1] is a table and **c**[2]~=nil ) `OR` ( **c**[2] is a table ): The values in **c**[1] will be logged at the function address, and those in **c**[2] will be logged at the return address.

**bpt** is a string or table of strings containing AOBs, that when any of the strings specified by **c** is present, the debugger will pause on the logpoint.
 
 * **count( {a, c}, {…}, … )** -> Takes a series of tables, one for each address. See ".attach(…)" for explanations of **a** and **c**. Use ".dumpRegisters(…)" to print counts of all values taken by **c**.
 
* **dumpRegisters( bin --[[Optional]], f --[[Optional]], k --[[Optional]] )** -> Force dump last stored registers to output.

If **bin**==:

1 -> Print only the data as raw hex, separated by `00` bytes

2 -> Non-pointer and non-table registers are printed as little endian hex rather than as arrays of bytes.

3 -> Everything but non-table registers is printed as little endian hex rather than as arrays of bytes.

Otherwise (default) -> Print all logged data as arrays of bytes.

**f** is a (full path to a) file name (use [[…]] quotes), where all the logged data will be dumped; if unspecified or nil, the data will be printed to the console, otherwise it will be dumped to the specified file path.

Argument **k** is the index printed by *printAttached()* before the address (e.g. "2: 1406E8CFF"), the breakpoint of this log will be removed. If no argument specified, it will dump last stored registers for all breakpoints and remove the breakpoints for them all.

* **dumpRegistersChrono( k --[[Optional]], bin --[[Optional]], f --[[Optional]] )** -> Force dump last stored registers to output in chronological order.

**k** is a table of at least 2 indexes (as printed by *printAttached()*) to be dumped.
  
If **bin**==:

1 -> Non-pointer and non-table registers are printed as little endian hex rather than as arrays of bytes.

2 -> Everything but non-table registers is printed as little endian hex rather than as arrays of bytes.

Otherwise (default) -> Print all logged data as arrays of bytes.

**f** is the same as in ".dumpRegisters(…)".

N.B. To use this, the log must be stopped.

* **jump( x, k --[[Optional]] )** -> Jump to last dumped (in the hex view) (if the dump was of a ".attach(…)" capture), #**x**'s array of bytes interpreted as an address. Argument **k** is the same as in ".dumpRegisters(…)", and only works when the last dump was not made using ".dumpRegistersChrono(…)" (even when it printed to file).

* **removeAttached( i --[[Optional]], b --[[Optional]] )** -> Remove attached breakpoint with address **i**, or, if b==true: the index **i** printed by *printAttached()* before the address (e.g. "2: 1406E8CFF"). If no arguments specified, it will remove all attached breakpoints.

* **stop( pr --[[Optional]], bin --[[Optional]], f --[[Optional]] )** -> Removes all breakpoints made by this extension and, if **pr**==true (print), dump all the logged data using ".dumpRegisters(…)". **bin** and **f** are the same as in ".dumpRegisters(…)".

* **printAttached()** -> Print all attached and logged breakpoints preceded by an index.

N.B. all data is displayed as arrays of bytes, unless **bin**==*1* or *2* in the situation described above. I suggest pasting the data into a notepad, removing everything except the byte hex and pasting it into a hex editor/viewer.

## traceCount.lua

#### Attach a breakpoint to an address ("traceCount.attach(…)") and: print instructions that are executed afterwards, sorted by the number of times they are executed or in the order in which they were executed. This is useful for finding repeating code e.g. single animations.

### Methods on (traceCount.…): 

* **attach( a, c, z --[[Optional]], s --[[Optional]], n --[[Optional]] )** -> Attach breakpoints to **a**: address or table of addresses (either in number [Use '0x…' for addresses in hexadecimal] or string, e.g. 'example.exe+7AE', form) (**If a table of addresses, then it will attach a breakpoint to the 1st element, then when it is hit it will attach one to the 2nd and so on until the last breakpoint is hit and then it will start the trace. This is useful for when the trace cannot escape system modules.**), and keep logging for **c** steps afterwards ("step into/over"). If **c** is a table, the trace will continue until the address reprsesented in the first element of the table is executed up to an optional limit, if specified by the 2nd element. If **n** is a specified, non-empty string, then it will save the trace by that string (see the *.saved()* method). If **z** == true, then it will break when the trace is over. If **s** is set to **true**, the module will step into, but step over code that that been executed before in the trace (useful for escaping many long loops), if **s** is a string or table of strings then the module will step into all modules specified by this string and "step out" of all addresses in modules not specified here, otherwise it will "step into".
  
* **attach_rw( a, c, w --[[Optional]], z --[[Optional]], s --[[Optional]], n --[[Optional]] )** -> Attach breakpoints on access of memory address **a**(/**a**[1]): address or table of addresses (with >=2 elements) (either in number [Use '0x…' for addresses in hexadecimal] or string, e.g. 'example.exe+7AE', form) (**If a table of addresses, then the first address in the table is the address to break on if accessed, and the trace will start only if the instruction that accessed **a**[1] was at one of the other addresses in the table.**), and keep logging for **c** steps afterwards ("step into/over"). If **w**=true, then the process will break on write, otherwise it will break on access. **z**, **s**, and **n** are the same as in "traceCount.attach(…)".

* **lite( a, c, s --[[Optional]], z --[[Optional]] )** -> Like "traceCount.attach(…)" but only the instructions are logged, so it's quicker. **a**, **c** and **z** are the same as in "traceCount.attach(…)".

If **s**==:

* 1 -> Step over.

* 2 -> Step into, but step over code that that been executed before in the trace (useful for escaping many long loops).

* Otherwise (default) -> Step into.

N.B. With methods "traceCount.attach/lite(…)", a window will popup telling you have many steps are remaining in your trace (if this is applicable). Also, the printed trace using this method will attempt to show any loops in compressed form.

* **isMidTrace()** -> Returns true/false re. whether the module is currently in a trace (could be useful for writing scripts).
 
* **litePrint( fileName --[[Optional]] )** -> **fileName** is a (full path to a) file name (use [[…]] quotes), where the last trace captured by "traceCount.lite(…)" will be saved; if unspecified or nil, the trace will be printed to the console.

* **condBp( a, c, s --[[Optional]], bf --[[Optional]] )** -> **a** is an address or table of addresses in string or number form, like in "traceCount.attach(…)". **c** is a string AOB or a number, or a table of these. If **c** is a table, and an element of **c** is a table, then all strings inside that table will be instruction patterns which will be compared against the instruction. **s** is the same as in "traceCount.attach(…)". **bf** is a number, a positive number of bytes around accesed memory addresses to look for **c**.

This method breaks when a register in an instruction, or one changed by an instruction, matches any AOB string or number in **c**.

N.B. To continue detection after a break, press "Step Into/Over" in the Memory Viewer.

To add extended registers (i.e. sub-registers) to Cheat Engine's in-built conditional breakpoints, see: [https://gist.github.com/crabshank/549a67e52b6fc298912cf55532de5b9d](https://gist.github.com/crabshank/549a67e52b6fc298912cf55532de5b9d)

* **stop()** -> Ends the trace, or it ends "traceCount.condBp(…)".

* **printHits( m --[[Optional]], p --[[Optional]],  n --[[Optional]], l --[[Optional]] , f --[[Optional]] , t --[[Optional]] )** -> 

If **m**==1: Prints all executed instructions in the order they were executed "#…", and the number of times they have been executed, in parentheses; if **m**==0 or nil: Prints in ascending order of times executed. 

**p** is a (full path to a) file name, where the trace will be saved; if unspecified or nil or `''`, the trace will be printed to the console (use [[…]] quotes) (".asm" extension is recommended).

If **n** is a specified, non-empty string, then it will print the saved trace saved with that name (see *.saved()* method); if an empty string it will print the current trace. 

If **l** (integer) if specified, the extension will only print instructions that have been executed >=**l** times, unless printing in the order of execution. 

If ***m**==1*, then **f** and **t**, if specified prints from the *f*th breakpoint hit to the **t**th.

* **save(n)** -> Save the current trace with the name of the non-empty string **n**

* **saved()** -> Print the names and information of saved traces.

* **query( a, s --[[Optional]] ,  n --[[Optional]] )** -> Query the trace for the presence, count, and indexes (order it was hit) of an address or table of addresses. 

**a** is an an address or table of addresses (in number or string form). 

If **s** is set to *true*, then it will query the trace for whether the address(es) was/were read or written to.

If **n** is a specified, non-empty string, then it will query the saved trace saved with that name (see *.saved()* method); if an empty string it will query the current trace.

* **compare(...)** -> Takes a series of strings -> **1st**: The name to save the comparison with; **2nd**: The trace from which to take information for the adresses present in all compared traces (*2nd string and beyond*). The output trace can be printed with *.printHits(…)* like any other.

* **delete( n --[[Optional]] )** -> If n is a string matching the name of a saved trace, it will delete that trace. If n is unspecified, it will delete all saved traces.

* **findWriteStack( aobs, m, b, f --[[Optional]] )** -> This code is to scan memory for desired aobs after instructions at the return addresses in the stack are ran, and will tell you between the running of which instructions, and where the target aob(s) appears in memory. **aobs** is a string or table of strings containing aobs. **m** is a string or table of strings containing module names (e.g. `myProgram.exe`) and any return address in the stack that is in any of these modules will have a breakpoint attached to them. **b** how deep (RSP+**b**) to probe the stack, if unspecified the function will probe the full stack. If **f**==true, force the method to not limit itself to scanning between RSP and RBP. N.B. Execute this code whilst the debugger is broken, this code will then delete all breakpoints and set up its own, then Run the program. BEWARE: the method will not self-terminate, so make sure that `traceCount.end_fw()` is commented out, ready to execute.

* **findWriteStep( i, aobs, b, f --[[Optional]], p --[[Optional]], m --[[Optional]] )** -> This code is to scan memory for desired aobs after key instructions are ran, and will tell you between the running of which instructions the target aob(s) appears in memory.

If **i**==:

* 1 -> Step over.

* 2 -> Step into, but step over code that that been executed before in the trace (useful for escaping many long loops).

* Otherwise (default) -> Step into.

**aobs** is a string or table of strings containing aobs. **b** is the address on which to set the initial breakpoint. **f** is the address which if the code breaks on, the code will terminate. **p** is a string or table of strings containing lua patterns that if the current instruction matches any of them, the code will scan the memory before and after this code is executed. **m** is a string or table of strings containing module names (e.g. `myProgram.exe`) and only if a broken address is in any of these modules will it be considered as a candidate for running an aob scan on or after this step. N.B. Delete any current breakpoints, execute this code, then Run the program.

* **end_fw()** -> This will force the termination of "findWriteStack/findWriteStep(…)".

N.B. When not in a trace, or when using traceCount.condBp(…): When a breakpoint is hit, the extension will make the main memory view's hex view jump to the last (or first if jmpFirst==true) (matching in .condBp(…)) memory address ('[…]') in the broken instruction. This will make it much easier to see what's around read memory addresses when stepping through the code. If there's are no memory addressed in the instruction, it will display the contents of the registers in the hex view, all 4-byte aligned. If the target process is currently in a breakpont, you can click an instruction in the disassembler and the memory view will jump in the aforementioned way for the address you clicked on. If the process is not currently broken, the memory view will jump to the last hardcoded (`[Some hex number]`) memory address (if such an address exists) in the selected line in the disassembler view.

## batchRW.lua

#### Simply attach breakpoints to selected addresses ("batchRW.attach(…)") and: print the addresses and turn them yellow in the address list if they are read or written to ("writeTo" argument in "batchRW.attach(…)").

### Methods on (batchRW.…): 

* **attach(s, z --[[Optional]] , onWrite --[[Optional]] , cond --[[Optional]] , col --[[Optional]] )** -> 
 
Attach breakpoints to address with index **s** (if eligible, otherwise will be attached to the next eligible address) ("Index" printed by "batchRW.printAddrs()") and **z**-1 eligible addresses after it (**z** in total, probably will not work if >4). If **z** is not specified, it will be set to 1. 

If **onWrite**==true, then it breaks if the address is written to, otherwise it breaks if the address is read.

**cond** holds condtions upon which the registration of the read/write depend. The argument takes the form of a string AOB or a table of the form `{number, number size in bytes}`, or a table with a mix of the two forms. N.B. AOB matches take precedence over number matches. 

**col** is a RGB hex string, or table of strings, like "FF0000". If **col** is unspecified, accessed addresses will turn yellow. If **col** is a table of strings, then it will change the colour of the address to the 1st element's colour and duing scanning, will ignore the addresses that are any colour represented in the table. If **col** is a string, then it will change the colour of the address string's colour and duing scanning, will ignore the addresses that are that string's colour.

Protip: use ```batchRW.attach(i*4,4)``` starting with i=0 and increment i by 1, to monitor addresses in batches of four. 

* **attach_loop(z, t, onWrite --[[Optional]]  , col --[[Optional]] )** -> 

Attach breakpoints to the current address list, **z** entries at-a-time, cycling through them every **t** milliseconds (150 recommended). See "batchRW.attach(…)" to see what **onWrite** and **col** do.

* **add(f, t, s --[[Optional]] , n --[[Optional]] )** -> Add **t** addresses from **f**, every **n** bytes, to the address list as type byte.
**f** is a numeric or string address. **t** is a number >=1 that specifies how many addresses to add. **n** specifies the number of bytes between the addresses of each byte added to the address list. **s** is 'base' if not specified or an empty string, and it is the prefix to the addresses' desccriptions.

* **keepCol( c --[[Optional]] )** ->  If **c** is not specified, it will be yellow. Deletes entries in the address list that are not the colour **c** (if string), or any colour not in **c** (if table).

* **end_loop()** -> Force end "batchRW.attach_loop(…)"

* **printAddrs()** -> Print all attachable addresses in the address list, with their indexes for "batchRW.attach(…)".

* **detachAll()** -> Remove all breakpoints set by this extension.

* **stack(d, b --[[Optional]] , m --[[Optional]] , f --[[Optional]] )** -> This method scans the stack for viable return addresses. **d** is an address(in string or number form, use '0x…' for addresses in hexadecimal) of an instruction that when that instruction is executed, the breakpoint will hit, *or* a table with: {address, onWrite}; where if **onWrite**==true, the breakpoint will hit if **address** is written to, and otherwise the breakpoint will hit when the **address** is accessed. **b** how deep (RSP+**b**) to probe the stack, if unspecified the function will probe the full stack. **m** is a string containing a module name; only addresses in module **m** will be logged. If **f**==true, force the method to not limit itself to scanning between RSP and RBP.

* **end_stack(p --[[Optional]])** -> **p** is a (full path to a) file name (use [[…]] quotes), where all the logged data will be dumped; if unspecified or nil, the data will be printed to the console, otherwise it will be dumped to the specified file path.

* **rsp(b --[[Optional]] , m --[[Optional]] , f --[[Optional]] )** -> Same as "batchRW.stack(…)", except it only works when the game is currently paused at a breakpoint. If **f**==true, force the method to not limit itself to scanning between RSP and RBP.

* **jump(i)** -> Jumps to the **i**th result, as shown by "Jump #" in the printout from "batchRW.end_stack/rsp(…)".

* **region(a)** -> Diplays memory regions containing address **a** (**a** may be a number [0x… for hexadecimal] or string).

## attachBpLog.lua

#### Log registers at a breakpoint, then print those registers if another breakpoint is hit. Used to provide extra data from earlier in the program's execution. Set a breakpoint on code that you know runs before the breakpoint you set with Cheat Engine's GUI. Useful for shared instructions.

#### Currently only outputs 64-bit raw hex data.

To use: place the the file into your autorun folder, open the LUA Engine and type in 'attachBpLog.' (without quotes), and then it will show you the methods listed below: 

### Methods on (attachBpLog.…): 

* **attachBp(t)** -> Attach logging breakpoint to address **t**, or, a table of addresses **t** (either in number [Use '0x…' for addresses in hexadecimal] or string, e.g. 'example.exe+7AE', form).

* **dumpRegisters( k --[[Optional]] )** -> Force dump last stored registers to output (Not recommended to use; done after Cheat Engine GUI set breakpoint hit, anyway). Argument **k** is the index printed by *printAttached()* before the address (e.g. "2: 1406E8CFF"). If no argument specified, it will dump last stored registers for all breakpoints.

* **removeAttachedBp( i --[[Optional]], b --[[Optional]] )** -> Remove attached breakpoint with address **i**, or, if b==true: the index **i** printed by *printAttached()* before the address (e.g. "2: 1406E8CFF"). If no arguments specified, it will remove all attached breakpoints.

* **printAttached()** -> Print all attached breakpoints preceded by an index.

## proxValues.lua

#### To find multiple values that lie in an area of memory of max size **m** bytes or an unlimited number of bytes (argument of 'proxValues.fullScan(m)', below).

To use: place the the file into your autorun folder, open the LUA Engine and type in 'proxValues.' (without quotes), and then it will show you the methods listed below: 

### Methods on (proxValues.…): 

* **addMemScan()** -> Add result of memory scan to the script, for processing.

* **resetAllResults()** -> Reset everything.

* **removeResult(i)** -> Remove the **i**th memscan result from the script

* **printFiltered( n --[[Optional]], m --[[Optional]] )** -> Print filtered results (usually done after a scan anyway):

         printFiltered(n) : Print all results with max. memory area size <=n
   
         printFiltered(n,m) : Print all results with max. memory area size >=n and <=m
    
         printFiltered(): Print all results

* **fullScan( m --[[Optional]] )** -> Go through all added memscan results to find all instances where a result of all the memscans are found in an area of memory of max size **m** bytes (**m** must be positive integer >=1), or an unlimited size of memory if no argument is specified.

* **jump(i)** -> Jump to last printed result (#**i**), in the hex view).

* **narrowDown( n --[[Optional]] )** -> If you have done a full scan and then added another memscan result, use this to further filter the results given by 'fullScan(m)'

        narrowDown(n) : Only keep and output results with max. memory area size <=n
        
        narrowDown() : Use previous memory area size
	
* **compare( t, r --[[Optional]] )** -> After using `.addMemScan()` at least twice, use this to print which addresses appear in the sets you sepecify with **t**. **t** is a table, or table of tables containing 2 numeric elements: {set #i, 0/1/2/3}; for the second element: 0 - > addresses contained in set #i, 1 - > addresses not contained in set #i, 2 - > addresses exclusively contained in set #i, , 3 - > addresses contained in all sets but set #i. **r** can be set to true to force the sets to be re-analysed, but they will be automatically, if: there are not yet any analysed results, or the number of added scans is different from the number there were when the results were last analysed.
***

## CETRACE reader x64.html

Load a .cetrace file, wait, and it will finish loading.

Clicking on the instruction line (above RAX) in different places (check the tooltip), will highlight the current all latter instances and the same goes for the registers.

The "Jump to..." buttons allow the user the jump to the next time a highlighted value changes.

"Remove tracking on all instructions" un-highlights everything.

N.B. traces with thousands of steps will use a lot of memory.

***

## Disassembler mnemonics.lua(.old)

The '.old' file will put the instructions' mnemonics in the "Comments" column in the disassembler, if you remove the '.old. extension and delete the 'Disassembler mnemonics.lua' file.

	Disassembler mnemonics.lua guide:
			u(8/16/32/64/128) - unsigned n-bit value
			i(8/16/32/64/128) - signed n-bit value
			f(32/64) - 32/64-bit float/double
			v(64/128/256/512) - n-bit vector
		Operations:
			zx(x) - zero-extend: place the operand-width bit pattern in the low bits, zero the rest
			sx(x) - sign-extend: replicate the sign bit upward
			sx32(x) - sign-extend to 32 bits specifically, then the write zero-extends
		Register/memory aliases:
			rax[0..3]=eax
			rax[0..1]=ax
			rax[0]=al
			rax[1]=ah
			r8[0..3]=r8d
			xmm0[0..3]=First 4 bytes of xmm0
			u64[rsp+0x8]=64 bits/8 bytes at rsp+0x8

		This file works for x64/x86 Assembly

N.B. place your own comments before the "〈" character.

***

## Hex viewer

Paste space-separated byte hex into the text area and it shows the data converted to a type of your choosing.

N.B.

* This is much faster than "Hex converter".

* Hovering over the (converted) bytes highlights them.

* Use of dark mode in your browser may sometimes make the colour the the underline in the display of the RGB byte hex the accurate one (rather than the background or border colour).

***

## Hex converter

Paste space-separated byte hex into the text area and wait for the processing to end. This is designed to make spotting struct values easier.

N.B.

* Click on a byte in the textarea or double click on the line for an address to prime the button "Set byte #…" to make this the base.

* Click on a line to highlight it (not just on hover), or use the auto highlighting button to search for lines matching your specfied conditions and then press the auto-higlight button.
  
* You can generate a cheat table containing all the highlighted values, or if there are no highlighted values it will create a generic cheat table with each entry being of type Byte. To add names to the addreses, edit the text box saying "base +/- …" and to change "base", select the base address and change its name. 'Group name' describes what the values are for, e.g. character struct. Change the array of bytes to on starting from the base address. Leaving the 'module name' box blank may give better results.
