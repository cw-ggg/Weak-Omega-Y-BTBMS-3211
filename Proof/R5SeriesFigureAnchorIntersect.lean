import R5SeriesFigureAnchorOld

/-! 在任意正父号单头的区间，精确判定与两个旧程序的交集。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank lanes stems)
open Nest (Block)
open BTBMS (Forest)
variable {K k j r i n : ℕ} {p q s t : Data}

theorem Window.tier (a : Window K j r p q) : tierY p.1 = K := by
  have z := congrArg (List.take 5) a.front
  have m := a.roof.wide
  rw [List.take_take,List.take_take,min_eq_left (by omega),(All.word a.roof.good).head] at z
  rw [tierY,← List.getElem?_take_of_lt (by decide : 1 < 5),z]
  change K+4-4=K;omega

theorem Window.compare (a : Window K j r p q) (e : EqualRank p.1 p.2) (d : Window k i n p t) :
    k = K ∧ i = j ∧ n = r ∧ t = q := by
  obtain rfl : k = K := d.tier.symm.trans a.tier
  exact ⟨rfl,d.unique e a⟩

theorem Window.no_good (a : Window K j r p q) (e : EqualRank p.1 p.2) (b : Good k p) : False := by
  have v := a.width_gt e
  exact a.bad e ((All.double b).shape j a.roof.wide v)

theorem Window.endpoint (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    Full p ↔ Occupied K j r q p ∧ body p = unit K := by
  constructor
  · rintro (⟨_,b⟩|⟨k,i,c⟩)
    · exact (a.no_good e b).elim
    obtain ⟨m,t,f,h,rfl⟩ := c
    rw [← f.terminal h] at a e ⊢
    have z : Occupied k i m t (pack i m t (unit k)) := ⟨unit _,(short_unit _).1,f.lower h,rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (z.window f h)
    exact ⟨z,(unpack f h (short_unit _).1 (f.lower h)).2.2.2.2.1⟩
  rintro ⟨⟨u,d,l,rfl⟩,h⟩
  have eq : u = unit K := (unpack a.roof g d l).2.2.2.2.1.symm.trans h
  rw [eq,a.roof.terminal g]
  exact .inr ⟨_,_,_,_,a.roof,g,rfl⟩

theorem Window.from_old (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r)
    (h : Old p) : Occupied K j r q p ∧ Last j q ∧ body p = unit K := by
  obtain ⟨v,k⟩ := (a.endpoint e g).mp (.inr h.dom)
  refine ⟨v,?_,k⟩
  obtain ⟨m,u,c,rfl⟩ := h
  obtain ⟨t,b,f,h⟩ := Nest.Floor.extend c
  obtain ⟨w,y⟩ := old_roof b f.good.tier.1
  have s : Occupied m (width u) (width u-1) t (Nest.Floor.single u) := by
    refine ⟨_,(short_unit _).1,w.lower y,?_⟩
    rw [w.terminal y,← erased b,h]
  obtain ⟨_,v',_,eq⟩ := a.compare e (s.window w y)
  rw [← v',← eq];exact b

theorem Window.from_stems (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    Nest.Floor.Full p ↔ Occupied K j r q p ∧ Last j q ∧ (body p = unit K ∨ Block K true (body p)) := by
  constructor
  · have old (h : Old p) : Occupied K j r q p ∧ Last j q ∧ (body p = unit K ∨ Block K true (body p)) := by
      obtain ⟨l,u,v⟩ := a.from_old e g h;exact ⟨l,u,.inl v⟩
    rintro (⟨k,b⟩|h)
    · cases b with
      | figure d => exact (a.no_good e d.good).elim
      | row m => exact (a.no_good e (row_good _ _)).elim
      | cap => exact old ⟨_,_,.start 0,by rw [Nest.Power.zero_row,Nest.Floor.start_single]⟩
      | @attach _ i s t w h d l =>
        obtain ⟨b,f⟩ := old_roof w h
        have u := (short_block d).1
        have z : Occupied k i (i-1) s (Nest.plug i s t) := ⟨_,u,l,prior_pack w h d l⟩
        obtain ⟨rfl,rfl,rfl,rfl⟩ := a.compare e (z.window b f)
        refine ⟨z,w,.inr ?_⟩
        rw [prior_pack w h d l,(unpack b f u l).2.2.2.2.1];exact d
    cases h with
    | tip c => exact old ⟨_,_,c,rfl⟩
    | repeatAt c n => exact (a.no_good e (Nest.Floor.repeats c n).2).elim
  rintro ⟨⟨u,d,l,rfl⟩,b,h⟩
  have o := a.roof
  obtain rfl : r = j-1 := o.public.1.symm.trans (All.left_dbl b.mark)
  rw [(unpack o g d l).2.2.2.2.1] at h
  rcases h with rfl|h
  · rw [o.terminal g,← erased b]
    obtain ⟨_,v⟩ := b.path
    exact .inr (.tip (.pre v b.wide))
  rw [← prior_pack b o.good.tier.1 h l]
  exact .inl ⟨_,.attach b o.good.tier.1 h l⟩

end R5Series.Figure.Gate
