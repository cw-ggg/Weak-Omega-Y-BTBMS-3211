import R5WPoolLocal

/-! A third base above both origins witnesses the standard comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WPool
open R5WInternal R5WCode R5WBlocks OneY.PairPTO.ACA Classical R5KProgram
open TBMS.Native Denumerable TBMSY.BTBMS.NER.Raw
open scoped R5WBlocks.Standard R5WCode
noncomputable section
variable {m : Nat} (D : Decoder m)

theorem earlier_present {y b i k l : Nat} (root : i < len StdM y)
    (p : present StdM (site StdM y b i) k) (h : l < k) : present StdM (site StdM y b i) l := by
  simp only [present,raw,number,bottom,layer,site,StdM.left_pair,StdM.right_pair,add_std] at p ⊢
  refine ⟨by omega,?_⟩
  rcases p.2 with ⟨r,e⟩|⟨r,e⟩
  · exact .inl ⟨r,Standard.earlier_active ⟨by simp [Standard.base,StdM.left_pair,StdM.right_pair,root],r⟩ e h⟩
  right
  exact ⟨r,fun j hj => e j ((lt_next StdM).mpr (((lt_next StdM).mp hj).trans (by omega)))⟩

theorem moved_std (y b i x c j a k : Nat) (h : b+i+(c+j) ≤ a) :
    raiseColumn 0 (a-(b+i)) (ofNat Column (get StdM y (i+k))) =
      raiseColumn 0 (a-(b+i+(c+j))) (ofNat Column (moved StdM (site StdM y b i) (site StdM x c j) k)) := by
  simp only [moved,raised_std,ofNat_encode,number,bottom,colAt,raw,layer,site,
    StdM.left_pair,StdM.right_pair,add_std,Standard.twiceCol]
  rw [show c+j+(a-(b+i+(c+j))) = a-(b+i) by omega]

theorem clean_std (y b i x c j a : Nat) (_hi : i < len StdM y) (hj : j < len StdM x)
    (bound : b+i+(c+j) ≤ a) :
    CleanLT StdM D (site StdM y b i) (site StdM x c j) ↔ script a y b i < script a x c j := by
  have inj : Function.Injective (ofNat Column) := fun s t e => by
    simpa only [encode_ofNat] using congrArg Encodable.encode e
  have eq (k : Nat) := moved_std y b i x c j a k bound
  have rev (k : Nat) := moved_std x c j y b i a k (by omega)
  simp only [show c+j+(b+i) = b+i+(c+j) by omega] at rev
  have same (k : Nat) (hk : 0 < k) (p : present StdM (site StdM x c j) k) :
      ofLex (script a y b i) k = ofLex (script a x c j) k ↔
        present StdM (site StdM y b i) k ∧ moved StdM (site StdM y b i) (site StdM x c j) k =
          moved StdM (site StdM x c j) (site StdM y b i) k := by
    by_cases q : present StdM (site StdM y b i) k
    · simp only [script,ofLex_toLex,if_neg hk.ne',if_pos p,if_pos q,WithBot.coe_eq_coe,
        eq k,rev k,(Standard.shift_col _).injective.eq_iff,inj.eq_iff,and_iff_right q]
    simp [script,hk.ne',p,q]
  have diff (k : Nat) (hk : 0 < k) (p : present StdM (site StdM x c j) k) :
      ofLex (script a y b i) k < ofLex (script a x c j) k ↔
        ¬present StdM (site StdM y b i) k ∨ EarlierCol StdM D
          (moved StdM (site StdM y b i) (site StdM x c j) k)
          (moved StdM (site StdM x c j) (site StdM y b i) k) := by
    by_cases q : present StdM (site StdM y b i) k
    · simp only [script,ofLex_toLex,if_neg hk.ne',if_pos p,if_true,WithBot.coe_lt_coe,
        eq k,rev k,(Standard.shift_col _).lt_iff_lt,Standard.earlier,q,not_true,false_or]
    simp [script,hk.ne',p,q]
  constructor
  · rintro ⟨k,_,hk,p,t,d⟩
    refine ⟨k,fun l hl => ?_,(diff _ hk p).mpr d⟩
    rcases Nat.eq_zero_or_pos l with rfl|pos
    · simp [script]
    have g := earlier_present hj p hl
    exact (same _ pos g).mpr (t _ hl pos g)
  rintro ⟨k,t,d⟩
  have hk : 0 < k := by by_contra! e; simp [script,Nat.eq_zero_of_le_zero e] at d
  have p : present StdM (site StdM x c j) k := by
    by_contra no
    simp [script,hk.ne',no] at d
  exact ⟨k,(shift_ge StdM _ _).trans_lt p.1,hk,p,fun l h u v => (same _ u v).mp (t l h),
    (diff k hk p).mp d⟩
end
end R5WPool
