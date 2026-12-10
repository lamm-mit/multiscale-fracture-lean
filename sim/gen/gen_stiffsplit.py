# Generates WienerHopf/StiffSplit.lean (the explicit harmonic solution is a text transform of
# WHData.exists_solution in Existence.lean).
import re
root='/root/work/LatticeFracture/LatticeFracture/WienerHopf/'
ex=open(root+'Existence.lean').read()
i=ex.index('set_option maxHeartbeats 1000000 in\n/-- The real part of the constructed profile')
j=ex.index('      tip := by simp }',i)+len('      tip := by simp }')
blk=ex[i:j]
blk=blk.replace('theorem WHData.exists_solution','theorem WHData.solution_explicit')
blk=blk.replace('''    ∃ (c₀ A φ C : ℝ) (U U1 U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w (-U 0) (-(kp / (k - m * w ^ 2))) c₀ A ξ₁ φ C (σ / 4)
        U U1 U2 := by''','''    ∃ (c₀ A φ C : ℝ) (U2 : ℝ → ℝ),
      LatticeCrackSolution k m kp w (-(UcF k (m * w ^ 2) kp σ Lp 0).re)
        (-(kp / (k - m * w ^ 2))) c₀ A ξ₁ φ C (σ / 4)
        (fun η => (UcF k (m * w ^ 2) kp σ Lp η).re)
        (fun η => (U1cF k (m * w ^ 2) kp σ Lp η).re) U2 := by''')
blk=blk.replace('''  refine ⟨c₀, A, φ, max Cd Cw, fun η => (UcF k (m * w ^ 2) kp σ Lp η).re,
    fun η => (U1cF k (m * w ^ 2) kp σ Lp η).re,
    fun η''','''  refine ⟨c₀, A, φ, max Cd Cw,
    fun η''')
assert 'solution_explicit' in blk and 'refine ⟨c₀, A, φ, max Cd Cw,\n' in blk
head=open('/root/work/num/gen2/stiffsplit_head.lean').read()
tail=open('/root/work/num/gen2/stiffsplit_tail.lean').read()
open(root+'StiffSplit.lean','w').write(head+blk+'\n\nend\n\n'+tail)
