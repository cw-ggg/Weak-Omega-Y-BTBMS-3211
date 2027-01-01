import R5ZStableScanYCharge
import R5ZStableScanYGroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableScanY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {w : Letter.Word} {x d : ℕ}

def segments (y : Y) (x : ℕ) := (copies y (copyRow x) y.length (x+1)).1

def simple (y : Y) (x : ℕ) := (segments y x).all (fun z => z.2 == z.1+1)

abbrev Blank := Pieces.blank Word Word Word

def light (n : ℕ) : Price := toLex ([],List.replicate n [])

theorem units (n : ℕ) : issueBill (List.replicate n Blank) = light (n+1) := by
  have k : gather (List.replicate n Blank) = toLex ([],List.replicate n []) := by
    cases n with
    | zero => rfl
    | succ n =>
      rw [List.replicate_succ,List.replicate_succ]
      change toLex ([],([] : Word)::(List.replicate n Blank).map (fun x => (ofLex x).2)) = _
      rw [List.map_replicate];rfl
  rw [issueBill,k,ordinary_bill,light,List.replicate_succ,credit_single]
  · rfl
  intro u h;obtain rfl := (List.mem_replicate.mp h).2;exact le_rfl

theorem blanks (t : after (code s) x < Fee.limit x 2 (level d))
    (b : simple s.val x = true) :
    readBundles (code s) (priceStop (code s)) (Forest.original.fill (code s)) x 2 (level d) =
      List.replicate (segments s.val x).length Blank := by
  have q : segments s.val x = rawRanges (code s) x 2 (level d) := by
    rw [segments,copy_eq x d,copies_eq (raw_ranges (code_order _) t) (by unfold len;omega)]
  rw [readBundles,←q,←List.map_const']
  apply List.map_congr_left
  rintro ⟨u,v⟩ m
  have e : v = u+1 := eq_of_beq (List.all_eq_true.mp b _ m)
  subst v;exact read_blank _ _ _ _ _

/-- (双宿主数，普通单位数)。未满价中保留 bill 加入的首个单位。 -/
def amount (y : Y) (x : ℕ) : Option (ℕ × ℕ) :=
  if num y x = 8 then some (0,0) else
  if 8 < num y x ∧ ¬ full y x ∧ outerStop y x = ystop y x ∧ simple y x then
    some (num y x - 9,(segments y x).length+1) else none

def payment (a : ℕ × ℕ) : Payment := Projection.mark 0 (Projection.lowFee a.1 (light a.2))

theorem amount_spec (a : Input s) (r : Root s x)
    (v : Forest.Relative.Readable (code s) Forest.original)
    {u : ℕ × ℕ} (run : amount s.val x = some u) :
    ranked s x = [payment u] ∧ num s.val x = (if u.2 = 0 then 8 else u.1 + 9) ∧
    (u.2 ≠ 0 → unbillAll (light u.2) = List.replicate (segments s.val x).length Blank) := by
  rw [amount] at run
  split at run
  next b =>
    obtain rfl := (Option.some.inj run).symm
    exact ⟨(base_fee r a b).2,b,fun h => (h rfl).elim⟩
  split at run
  next z =>
    obtain ⟨y,n,f,b⟩ := z
    obtain ⟨d,e,p,_⟩ := r.peak
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have t := not_not.mp (mt (full_iff s x (k+1)).mpr n)
    obtain ⟨g,j⟩ := private_fee a r p t v f
    have h := blanks t b
    have w : quote s x = light ((segments s.val x).length+1) := by
      rw [quote,quoteBody,quote_at (show Issuer (code s) x 2 (level (k+1)) from
        ⟨r.direct,last_paid r.direct p,Nat.succ_pos _⟩),h,units]
    rw [w] at g j
    rw [e,show k+1+8-9 = k by omega] at run
    obtain rfl := (Option.some.inj run).symm
    exact ⟨g,e,fun _ => j.trans h⟩
  contradiction
end R5ZStableScanY
