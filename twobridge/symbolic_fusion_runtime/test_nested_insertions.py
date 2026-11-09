"""Compare the shared-tree action with ordinary crossing and fusion evaluation."""
from copy import deepcopy
import tempfile
import unittest
from unittest.mock import patch
import generic as G
from meridian import full_twist
from nested_insertions import specification, diagonal_meridian, weights
from resident import Resident, fuse_local
from run import fused_norm


def sample(sign=1):
    prefix = [['cup', 1]]
    right = [['cap', 1]]
    marker = ['block_loop', 1, 2]
    meridian = [['crossing', 2, sign], ['crossing', 2, sign]]
    return {'cutouts': {'common_prefix': prefix, 'common_middle': [],
                        'common_right': right, 'gamma': marker, 'meridian': meridian},
            'designs': {side: {'diagram': {'instructions': prefix +
                (meridian if side == 'V' else []) + [marker] + right}}
                for side in ('U', 'V')}}


class NestedInsertionTests(unittest.TestCase):
    def test_diagonal_action_and_weights_match_crossings_without_recoupling(self):
        colors, original = G.serial_step((G.aa,G.aa), {(G.bb+G.bb,):G.F(1)}, ['cup',1])
        # Mix the pair channels first, rather than testing only a vacuum cup.
        colors, original = G.serial_step(colors, original, ['crossing',1,1])
        left = fuse_local(colors, original, 1, 2)
        for sign in (-1, 1):
            _, crossed = full_twist(colors, original, 2, sign)
            expected = fuse_local(colors, crossed, 1, 2)
            with patch.object(G, 'recouple', side_effect=AssertionError('insertion recoupling')), \
                 patch.object(G, 'serial_step', side_effect=AssertionError('crossing replay')):
                self.assertEqual(diagonal_meridian(colors,left,1,2,sign), expected)
                joint = weights(colors,left,left,1,2,sign,fused_norm)
            for side, frontier in [('U',left),('V',expected)]:
                reference = {}
                for state, value in frontier.items():
                    channel = state[0]
                    reference[channel] = reference.get(channel,G.F(0)) + value*left[state]*fused_norm(colors,state,1,2)
                self.assertEqual(joint[side], {c:v for c,v in reference.items() if v})

    def test_only_adapted_verified_words_are_selected(self):
        self.assertIsNotNone(specification(sample()))
        self.assertIsNone(specification({'designs':{}}))
        bad=sample();bad['designs']['V']['diagram']['instructions']=[]
        with self.assertRaisesRegex(ValueError,'reconstruct'):specification(bad)
        bad=sample();bad['cutouts']['meridian'][1]=['crossing',2,-1]
        with self.assertRaisesRegex(ValueError,'full twist'):specification(bad)
        nonnested=sample();nonnested['cutouts']['meridian']=[['crossing',1,1]]*2
        nonnested['designs']['V']['diagram']['instructions'][1:3]=nonnested['cutouts']['meridian']
        self.assertIsNone(specification(nonnested))
        middle=sample();middle['cutouts']['common_middle']=[['crossing',1,1]]
        for side,index in [('U',1),('V',3)]:
            middle['designs'][side]['diagram']['instructions'][index:index]=deepcopy(middle['cutouts']['common_middle'])
        self.assertIsNone(specification(middle))

    def test_resident_shards_and_restart_keep_both_weights(self):
        colors, original=G.serial_step((G.aa,G.aa),{(G.bb+G.bb,):G.F(1)},['cup',1])
        fused=fuse_local(colors,original,1,2)
        expected=weights(colors,fused,fused,1,2,1,fused_norm)
        for workers in (1,2):
            with tempfile.TemporaryDirectory() as tmp:
                for restart in (False,True):
                    resident=Resident(tmp,{},workers,reserve=1)
                    try:
                        self.assertEqual(resident.evaluate_nested(specification(sample())),expected)
                        self.assertFalse(any(e.get('phase','').startswith('V-') for e in resident.events))
                        if restart:
                            self.assertFalse(any('event' in e for e in resident.events))
                    finally:resident.close()

    def test_separate_meridian_path_matches_joint_weights_and_resumes(self):
        colors, original=G.serial_step((G.aa,G.aa),{(G.bb+G.bb,):G.F(1)},['cup',1])
        fused=fuse_local(colors,original,1,2)
        expected=weights(colors,fused,fused,1,2,1,fused_norm)
        for workers in (1,2):
            with tempfile.TemporaryDirectory() as tmp:
                for restart in (False,True):
                    resident=Resident(tmp,{},workers,reserve=1)
                    try:
                        self.assertEqual(resident.evaluate_separate_insertions(specification(sample())),expected)
                        if restart:self.assertFalse(any('event' in e for e in resident.events))
                    finally:resident.close()


if __name__=='__main__':unittest.main()
