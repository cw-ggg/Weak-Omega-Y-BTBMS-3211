import R5ZSelfWindowPeak
/-! 标尺所有正支的表。首六位之后，逐列重复同一个相邻峰。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace R5ZSelfWindow
open OmegaY.Normalization.Scale Table Machine OmegaY.Expansion Dynamics
open R5Z.LetterRun R5Z.StrongRun
open R5ZSelfWriteY (Valid represent)
open R5Series (board)
open OneY.Normalization (push)
noncomputable section

theorem basePeak : (board (part 0)).Peak 6 (bare 3 0) 5 := by
  obtain ⟨s,e,_,l,r⟩ := represent (g:=preGrid) (by unfold Valid;decide +kernel)
  have v := (restore_records (quickInput_ok s)).shows
  rw [r,l] at v
  have g : (part 0).val = s := by
    apply Subtype.ext;rw [partZero,e,R5ZFullWriteY.digits_eq];decide +kernel
  unfold board;rw [g]
  have b := v (by decide : 6 < 7)
  constructor
  · exact b.mp (by decide +kernel)
  intro a i p
  have q : ∀ x ∈ (restore preGrid).cols 6, x.1 ≤ bare 3 0 ∧ x.2 ≤ 5 := by decide +kernel
  have t := q _ (b.mpr p)
  exact ⟨t.1,fun _ => t.2⟩

theorem rootPeak : ∃ h, (board ruler).Peak 6 h 5 := by
  obtain ⟨h,a,p,e⟩ := lower_code (s:=ruler.val) (front:=[1,4,2,5,15,24]) (last:=51)
    word (by decide) (t:=(part 0).val) partZero
  change (board ruler).Peak 6 h a at p
  have w : (board ruler).n = 6+1 := by rw [board,code_n,len,word];rfl
  have y := R5Series.native ruler w p 1
  have m := congrArg Table.n y
  change (board (part 0)).n = _ at m
  rw [R5Series.term_n,board,code_n,len,partZero] at m
  change 7 = border 6 a 1 at m
  obtain rfl : a = 5 := by unfold border at m;omega
  exact ⟨h,p⟩

theorem partWidth (k : ℕ) : (board (part k)).n = 7+k := by
  obtain ⟨_,p⟩ := rootPeak
  have w : (board ruler).n = 6+1 := by rw [board,code_n,len,word];rfl
  rw [part,R5Series.native ruler w p,R5Series.term_n,border];omega

theorem shift (k : ℕ) : (board (part k)).Slide (board (part (k+1))) 5 1 (7+k) := by
  obtain ⟨_,p⟩ := rootPeak
  have w : (board ruler).n = 6+1 := by rw [board,code_n,len,word];rfl
  rw [←partWidth k,part,part,R5Series.native ruler w p,R5Series.native ruler w p]
  exact R5Series.periodic p (k+1)

theorem endPeak (k : ℕ) : (board (part k)).Peak (6+k) (bare 3 0) (5+k) := by
  induction k with
  | zero => exact basePeak
  | succ k ih =>
    have s := shift k
    rw [show 7+k=6+k+1 by omega] at s
    have p := s.peak (Single.push (by omega : 5 < 6+k) 1) ih
    rw [push_right (by omega : 5 ≤ 6+k),push_right (by omega : 5 ≤ 5+k)] at p
    exact p

theorem sameOfPrefix {s t : GeneratedExpr} (l : s.val.val <+: t.val.val) :
    (board s).Same (board t) (board s).n := by
  have v : s.val = Dynamics.take t.val (board s).n := by
    apply Subtype.ext;rw [board,code_n];exact List.prefix_iff_eq_take.mp l
  have e : board s = (board t).take (board s).n := by
    change code s.val = _;exact (congrArg code v).trans (code_take _ _)
  exact fun ⦃_ _ _⦄ d => by rw [e];exact take_same _ _ d

def Run (s : GeneratedExpr) (k : ℕ) : Prop :=
  start ++ [24] <+: s.val.val ∧ ∀ i ≤ k, (board s).Peak (6+i) (bare 3 0) (5+i)

theorem matchPeaks {s t : GeneratedExpr} {i : ℕ} {a : Addr}
    (e : (board s).Same (board t) (i+1)) (p : (board s).Peak (i+1) a i)
    (q : (board t).Peak (i+1) a i) : (board s).Same (board t) (i+2) := by
  apply e.column
  rw [R5ZChain.RankBridge.adjacent_clip p,R5ZChain.RankBridge.adjacent_clip q]
  intro g j _
  unfold R5ZChain.clip
  rw [e (Nat.lt_succ_self i),e.loc (Nat.lt_succ_self i)]

theorem runIff (k : ℕ) (s : GeneratedExpr) : (part k).val.val <+: s.val.val ↔ Run s k := by
  constructor
  · intro l
    refine ⟨?_,fun i h => ?_⟩
    · apply List.IsPrefix.trans _ ((nested (Nat.zero_le k)).trans l)
      rw [partZero];exact ⟨[50],rfl⟩
    have m := sameOfPrefix ((nested h).trans l)
    rw [partWidth] at m
    exact (endPeak i).transport fun {_ _} => m (by omega)
  rintro ⟨l,g⟩
  have d : (board s).Same (board (part k)) (7+k) := by
    induction k with
    | zero =>
      have r : (part 0).val.val.take 6 = start ++ [24] := by rw [partZero];rfl
      let u : GeneratedExpr := ⟨_,(part 0).property.take 6⟩
      have b := sameOfPrefix (s:=u) (t:=s) (show (part 0).val.val.take 6 <+: _ by rwa [r])
      have c := sameOfPrefix (s:=u) (t:=part 0) (List.take_prefix _ _)
      have y : (board u).n = 6 := by rw [board,code_n];change ((part 0).val.val.take 6).length = 6;rw [r];rfl
      rw [y] at b c
      exact matchPeaks (i:=5) (b.symm.trans c) (g 0 le_rfl) basePeak
    | succ k ih =>
      have b := ih (fun i y => g i (Nat.le_succ_of_le y))
      have c := sameOfPrefix (nested (Nat.le_succ k))
      rw [partWidth] at c
      have v := b.trans c
      have p := g (k+1) le_rfl
      have q := endPeak (k+1)
      rw [show 6+(k+1)=6+k+1 by omega,show 5+(k+1)=6+k by omega] at p q
      rw [show 7+k=6+k+1 by omega] at v
      rw [show 7+(k+1)=6+k+2 by omega]
      exact matchPeaks v p q
  have w := (g k le_rfl).bound
  have a := take_eq d (by omega) (partWidth _)
  have b : Dynamics.take s.val (7+k) = (part k).val := by
    apply code_injective;rw [code_take];exact a
  rw [List.prefix_iff_eq_take]
  have f : (part k).val.val.length = 7+k := by simpa [board,code_n,len] using partWidth k
  rw [f];exact congrArg Subtype.val b.symm
end
end R5ZSelfWindow
