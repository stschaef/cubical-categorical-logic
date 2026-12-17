{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.Equalizer
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Data.Sigma

open import Cubical.Categories.Category.Base
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Limits.Equalizer
open import Cubical.Categories.Presheaf.Base
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Presheaf.Constructions.Equalizer
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Base
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' ℓP ℓQ ℓPᴰ ℓQᴰ : Level

open Category
open Functor
open PshHom

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {P : Presheaf C ℓP} {Q : Presheaf C ℓQ} {α β : PshHom P Q}
  {Pᴰ : Presheafᴰ P Cᴰ ℓPᴰ} {Qᴰ : Presheafᴰ Q Cᴰ ℓQᴰ}
  (αᴰ : PshHomᴰ α Pᴰ Qᴰ) (βᴰ : PshHomᴰ β Pᴰ Qᴰ)
  where
  private
    module Pᴰ = PresheafᴰNotation Cᴰ P Pᴰ
    module Qᴰ = PresheafᴰNotation Cᴰ Q Qᴰ
    module Q∫ = PresheafNotation Qᴰ.∫
    Pᴰπ = reindPshᴰNatTrans (equalizerπ α β) Pᴰ
    module Pᴰπ = PresheafNotation Pᴰπ
    ∫α = ∫PshHomᴰ αᴰ
    ∫β = ∫PshHomᴰ βᴰ

    Agree : (x : (Cᴰ / EqualizerPsh α β) .ob) → Pᴰπ.p[ x ] → Type ℓQᴰ
    Agree (Γ , Γᴰ , p , e) pᴰ =
      αᴰ .N-ob (Γ , Γᴰ , p) pᴰ Qᴰ.≡[ e ] βᴰ .N-ob (Γ , Γᴰ , p) pᴰ

    isPropAgree : ∀ x pᴰ → isProp (Agree x pᴰ)
    isPropAgree _ _ = isOfHLevelPathP' 1 Qᴰ.isSetPshᴰ _ _

    agree-stable : ∀ {x y} (m : (Cᴰ / EqualizerPsh α β) [ x , y ])
      (pᴰ : Pᴰπ.p[ y ])
      → Agree y pᴰ → Agree x (Pᴰπ .F-hom m pᴰ)
    agree-stable {Δ , Δᴰ , p' , e'} {Γ , Γᴰ , p , e} (γ , γᴰ , q) pᴰ eᴰ =
      Qᴰ.rectify $ Qᴰ.≡out $
        cong (∫α .N-ob (Δ , Δᴰ)) (Pᴰ.⋆ᴰ-reind γᴰ _ pᴰ)
        ∙ ∫α .N-hom (Δ , Δᴰ) (Γ , Γᴰ) (γ , γᴰ) (p , pᴰ)
        ∙ cong ((γ , γᴰ) Q∫.⋆_) (ΣPathP (e , eᴰ))
        ∙ sym (∫β .N-hom (Δ , Δᴰ) (Γ , Γᴰ) (γ , γᴰ) (p , pᴰ))
        ∙ cong (∫β .N-ob (Δ , Δᴰ)) (sym (Pᴰ.⋆ᴰ-reind γᴰ _ pᴰ))

  EqualizerPshᴰ : Presheafᴰ (EqualizerPsh α β) Cᴰ (ℓ-max ℓPᴰ ℓQᴰ)
  EqualizerPshᴰ .F-ob x =
    (Σ[ pᴰ ∈ Pᴰπ.p[ x ] ] Agree x pᴰ)
    , isSetΣ Pᴰπ.isSetPsh (λ pᴰ → isProp→isSet (isPropAgree x pᴰ))
  EqualizerPshᴰ .F-hom m (pᴰ , eᴰ) = Pᴰπ .F-hom m pᴰ , agree-stable m pᴰ eᴰ
  EqualizerPshᴰ .F-id =
    funExt λ (pᴰ , eᴰ) → ΣPathPProp (isPropAgree _) (funExt⁻ (Pᴰπ .F-id) pᴰ)
  EqualizerPshᴰ .F-seq m m' =
    funExt λ (pᴰ , eᴰ) → ΣPathPProp (isPropAgree _)
      (funExt⁻ (Pᴰπ .F-seq m m') pᴰ)

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {P : Presheaf C ℓP}
  {Pᴰ : Presheafᴰ P Cᴰ ℓPᴰ} {Qᴰ : Presheafᴰ P Cᴰ ℓQᴰ}
  (αⱽ βⱽ : PshHomⱽ Pᴰ Qᴰ)
  where
  EqualizerPshⱽ : Presheafᴰ P Cᴰ (ℓ-max ℓPᴰ ℓQᴰ)
  EqualizerPshⱽ = EqualizerPsh αⱽ βⱽ

module _ {C : Category ℓC ℓC'} (Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ') where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ

  module _ {a b : C.ob} {f g : C [ a , b ]} {aᴰ : Cᴰ.ob[ a ]} {bᴰ : Cᴰ.ob[ b ]}
    (fᴰ : Cᴰ [ f ][ aᴰ , bᴰ ]) (gᴰ : Cᴰ [ g ][ aᴰ , bᴰ ])
    where
    EqualizerᴰSpec : Presheafᴰ (EqualizerSpec C f g) Cᴰ ℓCᴰ'
    EqualizerᴰSpec =
      EqualizerPshᴰ (yoRecᴰ (Cᴰ [-][-, bᴰ ]) fᴰ) (yoRecᴰ (Cᴰ [-][-, bᴰ ]) gᴰ)

    Equalizerᴰ : Equalizer C f g → Type _
    Equalizerᴰ = UniversalElementᴰ Cᴰ (EqualizerSpec C f g) EqualizerᴰSpec

  Equalizersᴰ : Equalizers C → Type _
  Equalizersᴰ eqs =
    ∀ {a b} {f g : C [ a , b ]} {aᴰ : Cᴰ.ob[ a ]} {bᴰ : Cᴰ.ob[ b ]}
      (fᴰ : Cᴰ [ f ][ aᴰ , bᴰ ]) (gᴰ : Cᴰ [ g ][ aᴰ , bᴰ ])
    → Equalizerᴰ fᴰ gᴰ (eqs f g)

  module _ {x : C.ob} {aᴰ bᴰ : Cᴰ.ob[ x ]}
    (fⱽ gⱽ : Cᴰ.v[ x ] [ aᴰ , bᴰ ])
    where
    EqualizerⱽSpec : Presheafⱽ x Cᴰ ℓCᴰ'
    EqualizerⱽSpec =
      EqualizerPshⱽ (yoRecⱽ (Cᴰ [-][-, bᴰ ]) fⱽ) (yoRecⱽ (Cᴰ [-][-, bᴰ ]) gⱽ)

    Equalizerⱽ : Type _
    Equalizerⱽ = Representableⱽ Cᴰ x EqualizerⱽSpec

  Equalizersⱽ : Type _
  Equalizersⱽ =
    ∀ {x} {aᴰ bᴰ : Cᴰ.ob[ x ]} (fⱽ gⱽ : Cᴰ.v[ x ] [ aᴰ , bᴰ ])
      → Equalizerⱽ fⱽ gⱽ

module EqualizerᴰNotation {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {a b} {f g : C [ a , b ]} {aᴰ bᴰ}
  {fᴰ : Cᴰ [ f ][ aᴰ , bᴰ ]} {gᴰ : Cᴰ [ g ][ aᴰ , bᴰ ]}
  (eq : Equalizer C f g)
  (eqᴰ : Equalizerᴰ Cᴰ fᴰ gᴰ eq)
  where
  private
    module Cᴰ = Fibers Cᴰ
    module eq = EqualizerNotation eq
    module eqᴰ = UniversalElementᴰNotation Cᴰ (EqualizerSpec C f g)
      (EqualizerᴰSpec Cᴰ fᴰ gᴰ) eqᴰ

  vertᴰ : Cᴰ.ob[ eq.vert ]
  vertᴰ = eqᴰ.vertexᴰ

  private
    agreeᴰ : ∀
      {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{h : C [ Γ , a ]}{p : h ⋆⟨ C ⟩ f ≡ h ⋆⟨ C ⟩ g}
      (hᴰ : Cᴰ [ h ][ Γᴰ , aᴰ ])
      → (hᴰ Cᴰ.⋆ᴰ fᴰ) Cᴰ.≡[ p ] (hᴰ Cᴰ.⋆ᴰ gᴰ)
      → PathP (λ i → Cᴰ [ p i ][ Γᴰ , bᴰ ])
          (yoRecᴰ (Cᴰ [-][-, bᴰ ]) fᴰ .N-ob (Γ , Γᴰ , h) hᴰ)
          (yoRecᴰ (Cᴰ [-][-, bᴰ ]) gᴰ .N-ob (Γ , Γᴰ , h) hᴰ)
    agreeᴰ hᴰ pᴰ = Cᴰ.rectify $ Cᴰ.≡out $
      sym (Cᴰ.reind-filler _) ∙ Cᴰ.≡in pᴰ ∙ Cᴰ.reind-filler _

  eqπᴰ : Cᴰ [ eq.eqπ ][ vertᴰ , aᴰ ]
  eqπᴰ = eqᴰ.elementᴰ .fst

  eqπ-eqᴰ : (eqπᴰ Cᴰ.⋆ᴰ fᴰ) Cᴰ.≡[ eq.eqπ-eq ] (eqπᴰ Cᴰ.⋆ᴰ gᴰ)
  eqπ-eqᴰ = Cᴰ.rectify $ Cᴰ.≡out $
    Cᴰ.reind-filler _ ∙ Cᴰ.≡in (eqᴰ.elementᴰ .snd) ∙ sym (Cᴰ.reind-filler _)

  eqIntroᴰ : ∀
    {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{h : C [ Γ , a ]}{p : h ⋆⟨ C ⟩ f ≡ h ⋆⟨ C ⟩ g}
    (hᴰ : Cᴰ [ h ][ Γᴰ , aᴰ ])
    → (hᴰ Cᴰ.⋆ᴰ fᴰ) Cᴰ.≡[ p ] (hᴰ Cᴰ.⋆ᴰ gᴰ)
    → Cᴰ [ eq.eqIntro h p ][ Γᴰ , vertᴰ ]
  eqIntroᴰ hᴰ pᴰ = eqᴰ.introᴰ (hᴰ , agreeᴰ hᴰ pᴰ)

  eqβᴰ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{h : C [ Γ , a ]}{p : h ⋆⟨ C ⟩ f ≡ h ⋆⟨ C ⟩ g}
    (hᴰ : Cᴰ [ h ][ Γᴰ , aᴰ ])
    (pᴰ : (hᴰ Cᴰ.⋆ᴰ fᴰ) Cᴰ.≡[ p ] (hᴰ Cᴰ.⋆ᴰ gᴰ))
    → (eqIntroᴰ hᴰ pᴰ Cᴰ.⋆ᴰ eqπᴰ) Cᴰ.∫≡ hᴰ
  eqβᴰ hᴰ pᴰ =
    Cᴰ.reind-filler _
    ∙ λ i → eqᴰ.∫βᴰ (hᴰ , agreeᴰ hᴰ pᴰ) i .fst .fst , eqᴰ.∫βᴰ
      (hᴰ , agreeᴰ hᴰ pᴰ) i .snd .fst

  eqηᴰ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{k : C [ Γ , eq.vert ]}
    {p : (k ⋆⟨ C ⟩ eq.eqπ) ⋆⟨ C ⟩ f ≡ (k ⋆⟨ C ⟩ eq.eqπ) ⋆⟨ C ⟩ g}
    (kᴰ : Cᴰ [ k ][ Γᴰ , vertᴰ ])
    (pᴰ : ((kᴰ Cᴰ.⋆ᴰ eqπᴰ) Cᴰ.⋆ᴰ fᴰ) Cᴰ.≡[ p ] ((kᴰ Cᴰ.⋆ᴰ eqπᴰ) Cᴰ.⋆ᴰ gᴰ))
    → kᴰ Cᴰ.∫≡ eqIntroᴰ (kᴰ Cᴰ.⋆ᴰ eqπᴰ) pᴰ
  eqηᴰ kᴰ pᴰ =
    eqᴰ.∫ηᴰ kᴰ
    ∙ eqᴰ.cong-introᴰ
        (ΣPathP
          ( ΣPathPProp (λ _ → Category.isSetHom C _ _) refl
          , ΣPathPProp (λ _ → isOfHLevelPathP' 1 Cᴰ.isSetHomᴰ _ _)
              (Cᴰ.rectify $ Cᴰ.≡out $ sym (Cᴰ.reind-filler _))))

module EqualizerⱽNotation {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {x} {aᴰ bᴰ}
  {fⱽ gⱽ : Fibers.v[_] Cᴰ x [ aᴰ , bᴰ ]}
  (eqⱽ : Equalizerⱽ Cᴰ fⱽ gⱽ)
  where
  private
    module C = Category C
    module Cᴰ = Fibers Cᴰ

  vertⱽ : Cᴰ.ob[ x ]
  vertⱽ = eqⱽ .fst

  _⋆eqπⱽ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{h : C [ Γ , x ]}
    → Cᴰ [ h ][ Γᴰ , vertⱽ ] → Cᴰ [ h ][ Γᴰ , aᴰ ]
  kᴰ ⋆eqπⱽ = eqⱽ .snd .PshIso.trans .N-ob (_ , _ , _) kᴰ .fst

  eqπⱽ : Cᴰ [ C.id ][ vertⱽ , aᴰ ]
  eqπⱽ = Cᴰ.idᴰ ⋆eqπⱽ

  eqπ-eqⱽ : (eqπⱽ Cᴰ.⋆ᴰ fⱽ) Cᴰ.∫≡ (eqπⱽ Cᴰ.⋆ᴰ gⱽ)
  eqπ-eqⱽ =
    Cᴰ.reind-filler _
    ∙ Cᴰ.≡in (eqⱽ .snd .PshIso.trans .N-ob (_ , _ , _) Cᴰ.idᴰ .snd)
    ∙ sym (Cᴰ.reind-filler _)

  eqIntroⱽ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{h : C [ Γ , x ]}
    (hᴰ : Cᴰ [ h ][ Γᴰ , aᴰ ])
    → (hᴰ Cᴰ.⋆ᴰ fⱽ) Cᴰ.∫≡ (hᴰ Cᴰ.⋆ᴰ gⱽ)
    → Cᴰ [ h ][ Γᴰ , vertⱽ ]
  eqIntroⱽ hᴰ p = eqⱽ .snd .PshIso.nIso (_ , _ , _) .fst
    (hᴰ , (Cᴰ.rectify $ Cᴰ.≡out $ sym (Cᴰ.reind-filler _) ∙ p
      ∙ Cᴰ.reind-filler _))

  eqβⱽ : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{h : C [ Γ , x ]}
    (hᴰ : Cᴰ [ h ][ Γᴰ , aᴰ ]) (p : (hᴰ Cᴰ.⋆ᴰ fⱽ) Cᴰ.∫≡ (hᴰ Cᴰ.⋆ᴰ gⱽ))
    → eqIntroⱽ hᴰ p ⋆eqπⱽ ≡ hᴰ
  eqβⱽ hᴰ p = cong fst (eqⱽ .snd .PshIso.nIso (_ , _ , _) .snd .fst _)

  eqπⱽ-mono : ∀ {Γ}{Γᴰ : Cᴰ.ob[ Γ ]}{h : C [ Γ , x ]}
    {kᴰ k'ᴰ : Cᴰ [ h ][ Γᴰ , vertⱽ ]}
    → kᴰ ⋆eqπⱽ ≡ k'ᴰ ⋆eqπⱽ → kᴰ ≡ k'ᴰ
  eqπⱽ-mono {kᴰ = kᴰ} {k'ᴰ} p =
    sym (eqⱽ .snd .PshIso.nIso (_ , _ , _) .snd .snd kᴰ)
    ∙ cong (eqⱽ .snd .PshIso.nIso (_ , _ , _) .fst)
        (ΣPathPProp (λ _ → Cᴰ.isSetHomᴰ _ _) p)
    ∙ eqⱽ .snd .PshIso.nIso (_ , _ , _) .snd .snd k'ᴰ
