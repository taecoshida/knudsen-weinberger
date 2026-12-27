"""Re-elaborate an expanded C05 statement, then demand specific type errors
when its contract is changed. Needs the fresh project objects on LEAN_PATH."""
from pathlib import Path
import re, subprocess, tempfile, sys
if not __debug__: raise RuntimeError('Use normal Python.')
root=Path(__file__).resolve().parent
dst=Path(sys.argv[1]).resolve()
dst.mkdir(parents=True,exist_ok=True)
lean=['lean','-j1','-DElab.async=false']
def run(f):
    return subprocess.run(lean+[f],cwd=root,capture_output=True,text=True)
p=run('KWSemantic.lean')
(dst/'KWSemantic.log').write_text(p.stdout+p.stderr)
if p.returncode or 'error:' in p.stdout or 'sorry' in p.stdout:
    raise SystemExit(p.stdout+p.stderr)
assert 'KW.R.Hereditary.C05' in p.stdout
src=(root/'KWSemantic.lean').read_text()
assert src.startswith('import KWC05\n')
body=src.split('\n',1)[1].split('-- Probe which')[0]+'end KW.R.Check\nend\n'
mutations=[
 ('single_global_bound','∀ x : E, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ n : ℕ, ∀ s ∈ K, s ⊆ U → s.ncard ≤ n',
  '∃ n : ℕ, ∀ s ∈ K, s.ncard ≤ n'),
 ('no_deletion','S (f a).val.val ⊆ S a.val','S (f a).val.val = S a.val'),
 ('drop_heredity_of_assignments','(∀ z, A z ⊆ K) ∧ (∀ z, ∀ a ∈ A z, ∀ b : Set E, b ⊆ a → b.Nonempty → b ∈ A z)','(∀ z, A z ⊆ K)'),
 ('drop_modulus','Modulus K A J →','True →'),
 ('omit_continuity','Continuous (M.write ∘ u.val) ∧ x =','True ∧ x ='),
 ('all_supports_fixed_in_homotopy','S (A.read (f x).val) ⊆ S (A.read x.val)','S (A.read (f x).val) = S (A.read x.val)')]
content='import KWC05\n'
expected={}
for i,(name,a,b) in enumerate(mutations):
    assert body.count(a)==1,a
    fragment=body.replace(a,b).replace('KW.R.Check','KW.R.Contract'+str(i))
    content+=fragment
    loc=content[:content.rindex('  Hereditary.C05.')].count('\n')+1
    expected[loc]=name
with tempfile.TemporaryDirectory(dir=root) as tmp:
    f=Path(tmp)/'Mutations.lean'
    f.write_text(content)
    p=run(str(f.relative_to(root)))
    msg=(p.stdout+p.stderr).replace(str(f.relative_to(root)),'Mutations.lean')
    (dst/'mutations.log').write_text(msg)
    if p.returncode!=1: raise SystemExit('Unexpected exit '+str(p.returncode))
    errors=re.findall(r'^Mutations\.lean:(\d+):\d+: error[^:]*:\s*([^\n]*)',msg,re.M)
    assert len(errors)==len(expected)==msg.count(': error'),errors
    assert {int(n) for n,_ in errors}==set(expected),errors
    assert all('type mismatch' in t.lower() for _,t in errors),errors
out='target\toutcome\nC05_expanded\tACCEPTED\n'+''.join(k+'\tTYPE_MISMATCH\n' for k in expected.values())
(dst/'contract.tsv').write_text(out)
print(out,end='')


# Additional C03 checks. Each variant must fail at the unchanged proof term.
src=(root/'KWPathsCheck.lean').read_text()
p=run('KWPathsCheck.lean')
(dst/'paths.log').write_text(p.stdout+p.stderr)
assert p.returncode==0,p.stdout+p.stderr
checks=[('category_inequality','acat x = dcat x','acat x ≠ dcat x','KW.metrizable_version X'),
        ('sequential_inequality','ATC X hr = dTC X hr','ATC X hr ≠ dTC X hr','KW.metrizable_version X'),
        ('shift_stage','(low E) f n))','(low E) f (n+1)))','KW.R.allFibres hp o f'),
        ('zero_offset','f (k+1)','f k','KW.R.allFibres hp o f')]
expected={}
content='import KWC05\n'
for i,(name,a,b,target) in enumerate(checks):
    assert src.count(a)==1
    content+=src.split('\n',1)[1].replace(a,b).replace('PathContract','StageTest'+str(i))
    expected[content[:content.rindex('  '+target)].count('\n')+1]=name
with tempfile.TemporaryDirectory(dir=root) as tmp:
    f=Path(tmp)/'StageTests.lean'
    f.write_text(content)
    p=run(str(f.relative_to(root)))
    msg=(p.stdout+p.stderr).replace(str(f.relative_to(root)),'StageTests.lean')
    (dst/'stage-tests.log').write_text(msg)
    errors=re.findall(r'^StageTests\.lean:(\d+):\d+: error[^:]*:\s*([^\n]*)',msg,re.M)
    assert p.returncode==1 and len(errors)==len(expected)==msg.count(': error'),msg
    assert {int(n) for n,_ in errors}==set(expected),errors
    assert all('type mismatch' in t.lower() for _,t in errors),errors
out='target\toutcome\nmetrizable_version\tACCEPTED\nallFibres\tACCEPTED\n'+''.join(k+'\tTYPE_MISMATCH\n' for k in expected.values())
(dst/'paths.tsv').write_text(out)
print(out,end='')
