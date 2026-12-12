import json
from pathlib import Path
import tempfile
import unittest
from maith_descent_intake import artifact, read_candidate, lean_source, audit_log, NAMES

class IntakeTests(unittest.TestCase):
    def test_browser_fixture(self):
        fixture=Path(__file__).parent.parent/'research/maith-intake/candidate-20502.json'
        a=read_candidate(fixture)
        self.assertEqual(a,artifact('20502',500))
        self.assertTrue(a['found'])
        self.assertEqual(a['parent'],'2952298')
        self.assertEqual(a['bound'],'15')
        self.assertIn('theorem candidate_comparison',lean_source(a))
    def test_bounds_and_no_witness(self):
        self.assertFalse(artifact('0',500)['found'])
        self.assertFalse(artifact('20502',0)['found'])
        for k,cap in [('00',1),('1; echo fail',1),('1'*31,1),('1',2001),('1',True)]:
            with self.assertRaises(ValueError):
                artifact(k,cap)
    def test_forgery(self):
        a=artifact('20502',500)
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'bad.json'
            for b in [dict(a,evidence='kernel-certified'),dict(a,found=1),dict(a,parent='1'),dict(a,left=dict(a['left'],values=['1'])),dict(a,extra=True)]:
                p.write_text(json.dumps(b))
                with self.assertRaises(ValueError):
                    read_candidate(p)
            p.write_text('{"parameter":"0","parameter":"1"}')
            with self.assertRaises(ValueError):
                read_candidate(p)
    def test_axiom_audit(self):
        good='\n'.join("'"+n+"' does not depend on any axioms" for n in NAMES)
        self.assertEqual(audit_log(good),dict.fromkeys(NAMES,[]))
        for bad in ['',good+'\n'+good,good.replace("does not depend on any axioms","depends on axioms: [sorryAx]",1)]:
            with self.assertRaises(ValueError):
                audit_log(bad)

if __name__=='__main__':
    unittest.main()
