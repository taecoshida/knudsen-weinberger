"""Audit the packaged declarations. Never run with assertion checks disabled."""
import re,sys,hashlib,collections
from pathlib import Path
if not __debug__: raise RuntimeError("Do not run with -O")
root=Path(__file__).resolve().parent
logdir=Path(sys.argv[1]) if len(sys.argv)>1 else root/'evidence'
modules=["KWComplete","KWSanity","KWRegular","KWWasserstein","KWCover","KWComparison","KWC05Base","KWScarf","KWBrouwer","KWC05"]
assert hashlib.sha256((root/'CLAIMS.md').read_bytes()).hexdigest()=='e05e97b0de8d8938aaff8853d83f057c9dfc2d143bc92d93b3bb7d2b23dc455b'
names={}
for mod in modules:
    f=root/(mod+'.lean')
    s=f.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx|run_cmd|opaque|extern|decreasing_by_sorry)\b',s),mod
    ns=[]; decls=[]
    for i,line in enumerate(s.splitlines(),1):
        if line.startswith('namespace '):ns.append(line.split()[1])
        if line.startswith('end ') and ns and line.split()[1]==ns[-1]:ns.pop()
        m=re.match(r'^(?:@\[[^\]]+\] )?(theorem|lemma) ([^\s:]+)',line)
        if m:
            n='.'.join(ns+[m[2]])
            assert n not in names,n
            names[n]=(f.name,i)
            decls.append(n)
    assert not ns,ns
    print(mod,len(decls))
audit='import KWC05\nimport KWSanity\nset_option pp.fullNames true\n'+''.join('#print axioms '+name+'\n' for name in names)
if '--make' in sys.argv:
    (root/'KWAudit.lean').write_text(audit);print('Wrote',len(names),'probes.');sys.exit(0)
assert audit==(root/'KWAudit.lean').read_text()
log=(logdir/'KWAudit.log').read_text()
assert not re.search(r': error[:(]|declaration uses .sorry.',log)
for mod in modules:
    compiler=(logdir/(mod+'.log')).read_text()
    assert not re.search(r': error[:(]|declaration uses .sorry.',compiler),mod
allowed={'propext','Classical.choice','Quot.sound'}
seen={}
for n,ax,z in re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]|'(\S+)' does not depend on any axioms",log):
    a=set(map(str.strip,ax.split(','))) if n else set()
    assert a<=allowed,(n,a)
    assert (n or z) not in seen
    seen[n or z]=','.join(sorted(a))
assert set(seen)==set(names),(set(names)-set(seen),set(seen)-set(names))
(logdir/'declarations.tsv').write_text('name\tfile\tline\taxioms\n'+''.join(f'{n}\t{f}\t{i}\t{seen[n]}\n' for n,(f,i) in names.items()))
print('Passed',len(names),'theorem/lemma probes. Allowed:',sorted(allowed))
print('C05 dependencies:',seen['KW.R.Hereditary.C05'])

