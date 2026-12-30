import R5SeriesFigureCycleRun

/-! 原域在每个正父号单出口后同时拒绝越过首组上确界的整段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Cycle
open R5Translator (EqualRank waves)
open R5PointAnchor (code)
open Fall (Mark marked four whole)
open Wave (peak)
variable {K j r n m i : ℕ} {p q s t : Data} {δ : Bool}

theorem refused (b : Mark K j r p s) (e : EqualRank t.1 t.2) (l : (peak s).2 < t.2) (u : t.2 ≤ (crest s).2) :
    Refused waves t := by
  obtain ⟨w,_,_,_,v⟩ := sync b e ((Wave.bottom_peak b).trans l) u
  apply Gate.refused _ e
  intro d
  have a := (Wave.success_iff _).mpr ((Wave.graph _ _).mp d)
  have k := ((Wave.positive_exact w e b.pos).mp a).2
  rw [v] at k
  rcases k with rfl|⟨n,_,_,rfl|⟨z,h,k⟩⟩
  · exact lt_irrefl _ l
  · exact l.not_ge (Wave.under b n).le
  have y := (Fall.point (Wave.floor b n) (Wave.cap b n) z.short.1 h).2.2.2
  exact l.not_ge ((congrArg Prod.snd k).trans_le (y.trans (Wave.ceiling b n)).le)

theorem Shape.iter (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n : ℕ) :
    Shape K δ (iterate (pack j r p q) n) := by rw [← first];exact .row a g d l n 0

theorem tiny (a : Roof K j r p) (d : Short K q) (h : Tight j r (pack j r p q)) : q = unit K := by
  have k := h.2.1
  rw [width_pack a,Nat.add_left_cancel_iff] at k
  obtain ⟨v,z,rfl,w⟩ := Zero.real d
  obtain ⟨cs,e⟩ := R5Global.Ordinary.front w.1.info.1
  change (code z).columns.length = 1 at k
  rw [e,List.length_cons,Nat.succ_inj] at k;rw [List.length_eq_zero_iff.mp k] at e
  have i : (raw v z).2 = (unit K).2 := All.cols_inj (p:=raw v z) (q:=unit K) (by
    change (code z).columns = _;rw [e,cols,unit,R4Validity.columns];rfl)
  exact Prod.ext ((w.1.equal (short_unit _).1).mpr i) i

theorem second (a : Roof K j r p) (g : 0 < r) (d : Short K q) (l : q.2 < p.2)
    (h : Tight j r (pack j r p q)) : top (pack j r p q) = pack j r p (bump q) := by
  have m := marked a g d l
  have k := (immediate_eq m h).2
  have i := (Zero.lower d).1
  have f : (top (pack j r p q)).1 = (pack j r p (bump q)).1 := by
    simp only [top,pack,bump,Affine.step,List.drop_append_of_le_length i.le,List.map_append,List.map_singleton,
      List.append_assoc,a.digits,show 2+(Affine.num p.1 (r+2)+2)-3 = 5 by omega]
  have r0 := (occupy a g d.bump.1 (under_bump a g d.1 l)).1
  exact Prod.ext f (((immediate m h).upper.rank.identify r0.rank).mp f)

theorem Shape.limit_at (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) :
    Shape K δ (limit j r (pack j r p q)) := by
  unfold limit;split
  · rename_i h;rw [second a g d.short l h]
    have v := under_bump a g d.short.1 l
    obtain rfl := tiny a d.short h
    exact .port a g (.base (Zero.Form.one _).bump) v
  exact .high a g d l ‹_›

theorem added_limit (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2)
    (h : ¬ Tight j r (pack j r p q)) : Added (crest (pack j r p q)) := by
  have e := (Shape.high (δ:=false) a g d l h).pair
  exact ⟨e,refused (marked a g d.short l) e.2.2 (inside (marked a g d.short l) 1).2 le_rfl⟩

theorem added_iter (a : Roof K j r p) (g : 0 < r) (d : Shape K true q) (l : q.2 < p.2) (n : ℕ) :
    Added (iterate (pack j r p q) (n+2)) := by
  have b := marked a g d.short l
  have e := (Shape.iter (δ:=false) a g d l (n+2)).pair
  exact ⟨e,refused b e.2.2 (order b (by omega : 1 < n+2)) (inside b _).2.le⟩

end R5Series.Figure.Gate.Cycle
