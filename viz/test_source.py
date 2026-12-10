import tempfile,unittest,json
from pathlib import Path
from source import parse,extract,closure
class Tests(unittest.TestCase):
 def test_parser(self):
  a,b=parse('''/- import Fake /- theorem no : True -/ -/
import A.B C
-- theorem nope : True
@[simp] private theorem foo_bar : True := by trivial
lemma second' : True := by trivial
def msg := "theorem bad : True"
''');self.assertEqual(a,['A.B','C']);self.assertEqual(b,['foo_bar',"second'"])
 def test_closure(self):
  with tempfile.TemporaryDirectory() as t:
   p=Path(t);(p/'Main.lean').write_text('import Middle\n theorem main : True := by trivial\n');(p/'Middle.lean').write_text('import Potential\nlemma result : True := by trivial\n');(p/'Potential.lean').write_text('theorem pot : True := by trivial\n')
   d,a,f=extract(p);dep,path=closure(d,'Main','Potential');self.assertEqual(path,('Main','Middle','Potential'));self.assertEqual(sum(map(len,a.values())),3)
if __name__=='__main__':unittest.main()
