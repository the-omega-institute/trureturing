using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class ZeroAngleCuspAnnulusDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Horoballs =
        LibraryNoteRef.Create("D5/L/Convexity/prosanov2020idealpolyhedral");

    private static readonly LibraryNoteRef OctahedralSection =
        LibraryNoteRef.Create("D5/L/Convexity/dohuipurcell2025rodvolume");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ideal octahedron has an exact local cusp return and sharp adjacent horoball cutoff.",
        H("Cusp geometry of the ideal octahedron"),
        Blocks(
            Paragraph(Text("Use Lorentz coordinates (t,x,y,z) with height q=t−x and screen coordinates U=y+z and V=y−z.")),
            Describe.Lean(DescribeId.Create("zero-octahedron-section"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.section_square"),
                H("The face inequalities cut out a square below height one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(OctahedralSection),
                Blocks(Paragraph(Text("On the Lorentz unit sheet, assume 0<q<1. The four face inequalities at the ray (1,1,0,0) and the four strict opposite-face inequalities hold exactly when |U| and |V| are at most q. The coordinate width in either direction is 2q."))),
                DescribeRole.Theorem),
            Paragraph(Text("The frozen ConicalCuspFirstJet screen and axial formulas at parameter one give the unfolded return. Apply the negative-face reflection first in each of n pairs. The return preserves q and V and adds 4nq to U. Each face normal pairs to zero with the null vector (1,1,0,0), so each reflection fixes the vector itself. On the unit sheet at 0<q<1, the ratio of displacement to coordinate width is 2n.")),
            MarkedCuspApplication(),
            Describe.Lean(DescribeId.Create("zero-octahedron-adjacent-packing"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_horoballs_overlap_iff"),
                H("Adjacent open horoballs meet exactly above the product cutoff"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Horoballs),
                Blocks(Paragraph(Text("On the future unit sheet take positive cutoffs A and B on t−x and t−y. There is a point strictly below both cutoffs exactly when 2AB>1. The forward direction uses the identity 2(t−x)(t−y)−1=(t−x−y)²+z². For the reverse direction take a between 1/(2B) and A, then set b=1/(2a) and use the point (a+b,b,a,0)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-octahedron-adjacent-contact"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.adjacent_contact"),
                H("The cutoff boundary has one explicit contact point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Horoballs),
                Blocks(Paragraph(Text("If A,B>0 and 2AB=1, the future unit point (A+B,B,A,0) is the unique common point of the bounding horospheres. The squared terms in the product identity both vanish there, placing it on the edge between the two rays."))),
                DescribeRole.Theorem),
            Paragraph(Text("The antipodal levels are t−x and t+x. Their product on the unit sheet is 1+y²+z². If t−x>0 and each level is strictly below a cutoff at most one, their product is strictly below one, which is impossible.")),
            Paragraph(Text("The attachment to the finite edge-star carrier, the metric quotient and positive-angle gluing remain separate geometric obligations.")))));

    private static DocumentBlock MarkedCuspApplication() =>
        new DocumentBlock.Section(H("Ambient developing holonomy of a marked doubled octahedral cusp"), Blocks(
            Paragraph(Text(
                "Wenlin Zhang (AlyciaBHZ) gives the full ambient old-strip and polar-double return calculation and its pointwise faithfulness in the marked square-strip cusp. "
                + "[Original registration](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7539803891) · "
                + "[Original submission #42008](https://github.com/the-omega-institute/trureturing/pull/42008) · "
                + "[Original Lean proof](https://github.com/the-omega-institute/trureturing/blob/635fb29061657fb96217037cd44096ebaa836be2/D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedCuspHolonomy.lean) · "
                + "[Original exposition](https://github.com/the-omega-institute/trureturing/blob/635fb29061657fb96217037cd44096ebaa836be2/Blueprint/D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedCuspHolonomy.md)")),
            Paragraph(Text(
                "Use the original LC carrier of four arbitrary real coordinates X=(u,v,y,z). Equality is coordinatewise (LC.coord_ext). "
                + "The chart from ConicalCuspFirstJet.LorentzPoint is (t,x,y,z) ↦ (t−x,t+x,y,z), with inverse ((v+u)/2,(v−u)/2,y,z). "
                + "The quadratic form Q(X)=−uv+y²+z² equals ZeroAngleCuspAnnulus.lor(p,p) in the original chart and half of IdealAxialHolonomy.lorentz(X,X) on its tuple V. "
                + "Here u is the height q above, while U=y+z and V=y−z are the unnormalized screen reads. "
                + "The inverse charts and both form correspondences were checked on dev a835af67c31e2424cddc6d30392785a4f2592e88. "
                + "[Pinned Lorentz chart](https://github.com/the-omega-institute/trureturing/blob/a835af67c31e2424cddc6d30392785a4f2592e88/D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.lean#L297-L305) · "
                + "[Pinned split form](https://github.com/the-omega-institute/trureturing/blob/a835af67c31e2424cddc6d30392785a4f2592e88/D5/S3/Geometry/Hyperideal/ProjectiveVolume/IdealAxialHolonomy.lean#L17-L24) · "
                + "[Pinned unit-sheet form](https://github.com/the-omega-institute/trureturing/blob/a835af67c31e2424cddc6d30392785a4f2592e88/D5/S3/Geometry/Hyperideal/ProjectiveVolume/ZeroAngleCuspAnnulus.lean#L19-L24)")),
            Paragraph(Text(
                "For any real a,b define the parabolic shift P(a,b)X=(u, v+2ay+2bz+(a²+b²)u, y+au, z+bu). "
                + "Substitution gives Q(P(a,b)X)=Q(X) and P(a,b)∘P(c,e)=P(a+c,b+e) for every real c,e. "
                + "The mixed terms in the second coordinate are 2( ac+be )u, giving the squared norm of the sum. "
                + "Consequently P(0,0) is identity, P(−a,−b) is the inverse, and the shifts commute.")),
            Paragraph(Text(
                "Put w=sideInner(a,b,X)=−u+ay+bz and R(a,b)X=(u,v−2w,y−aw,z−bw). "
                + "For all real a,b the map fixes the face w=0 pointwise. If a²+b²=2, the quadratic form changes by (a²+b²−2)w²=0 and the new value of w is −w, so R is an involution. "
                + "In particular the four sign choices a,b∈{−1,1} reflect in the four literal planes ay+bz=u incident to the cusp ray. "
                + "With B equal to half the pinned split bilinear form and N=(0,2,a,b), B(N,X)=w and B(N,N)=2 under the norm condition. "
                + "The map is X−B(N,X)N, the application of Mathlib Module.reflection with functional B(N,·) taking value 2 on N. "
                + "The local self-face specialization of LorentzFaceSeam.glue with unit normal N/√2 and identity tangential match has the same expression. The general seam theorem requires the supplied matched frames and unit normals. "
                + "[Pinned reflection definition and involution](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Reflection.lean#L67-L116) · "
                + "[Pinned face seam](https://github.com/the-omega-institute/trureturing/blob/a835af67c31e2424cddc6d30392785a4f2592e88/D5/S3/Geometry/Hyperideal/ProjectiveVolume/LorentzFaceSeam.lean#L50-L120)")),
            Paragraph(Text(
                "For every a,b with a²+b²=2, apply R(−a,−b) first and R(a,b) second. "
                + "The two opposite normals have cross evaluations −2 in the reflection functionals, so the parameter of Module.reflection_mul_reflection_pow_apply is (−2)(−2)−2=2. "
                + "Its power-one formula with Polynomial.Chebyshev.S_eval_two gives R(a,b)∘R(−a,−b)=P(2a,2b). "
                + "The additive composition law of P then transports powers by map_pow. For every k∈ℕ the kth iterate on X is "
                + "P(2ka,2kb)X=(u, v+4k(ay+bz)+8k²u, y+2kau, z+2kbu). "
                + "This includes k=0 and u=0, where the latter still permits a change of v by 4k(ay+bz). "
                + "[Pinned reflection product](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/LinearAlgebra/Reflection.lean#L176-L200) · "
                + "[Pinned Chebyshev evaluation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L686-L704) · "
                + "[Pinned power transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Algebra/Group/Hom/Defs.lean#L475-L480)")),
            Paragraph(Text(
                "For every real strip parameter d and integers m,n, define M_d(m,n)X=P(dm+2n,dm−2n)X, with both integers cast to ℝ. "
                + "Composition gives M_d(m,n)∘M_d(m′,n′)=M_d(m+m′,n+n′), with identity M_d(0,0) and inverse M_d(−m,−n). "
                + "In the cusp-adapted signs, take d=2k for any k∈ℕ. At the same arbitrary X the old word [R(1,1)∘R(−1,−1)] iterated k times equals M_(2k)(1,0)X "
                + "=(u,v+4k(y+z)+8k²u,y+2ku,z+2ku), and the polar word R(1,−1)∘R(−1,1) equals M_(2k)(0,1)X "
                + "=(u,v+4(y−z)+8u,y+2u,z−2u). In particular both generators factor through one additive marking and commute, including their signed powers. "
                + "For k=0 the old word is identity and the polar word remains P(2,−2). On u=0 both leave y,z fixed but change v by 4k(y+z) and 4(y−z), respectively. "
                + "For k=2 at X=(1,3,2,−1), the two outputs are (1,43,6,3) and (1,23,4,−3).")),
            Paragraph(Text(
                "The frozen ConicalCuspFirstJet.physicalReturn_screenAction and actualScreenReturn_hasDerivAt at τ=1 give the old shear on (u,U), and physicalReturn_axialCoordinates fixes (u,V). "
                + "The common u read is repeated at τ=1, so these projections read only three independent coordinates. The full reflection calculation supplies v even on u=0. "
                + "The change z↦−z interchanges the two screen directions and their signed face normals. "
                + "[Pinned conical return](https://github.com/the-omega-institute/trureturing/blob/a835af67c31e2424cddc6d30392785a4f2592e88/D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.lean#L285-L373)")),
            Paragraph(Text(
                "For every real d≠0 and every X with u≠0, the action is faithful at that point on the integer marks. "
                + "If M_d(m,n)X=M_d(m′,n′)X, adding and subtracting the two transverse coordinate equalities gives d(m−m′)u=0 and (n−n′)u=0. "
                + "Cancellation in ℝ and Int.cast_inj give m=m′ and n=n′. In particular M_d(1,0)X≠X, and each nonzero mark has no fixed point off the cusp null plane u=0, hence no open fixed set in the ambient carrier. "
                + "For d=0 the first mark collapses, and at X=(0,1,0,0) all marks fix X. "
                + "On the full plane u=0 the second coordinate of M_d(m,n)X is v+2dm(y+z)+4n(y−z), so the plane is preserved but pointwise motion can persist. "
                + "[Pinned integer cast injectivity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Int/Cast/Lemmas.lean#L56-L72)")),
            Paragraph(Text(
                "At height u=1, for arbitrary real d and integer marks, let Δy and Δz be the transverse coordinate changes under M_d(m,n). "
                + "Then (Δy+Δz)/2=dm, (Δy−Δz)/2=2n and Δy²+Δz²=2d²m²+8n². "
                + "The algebraic identities require only u=1. On the future unit sheet this is the normalized horospherical displacement in square-side units, with length measured in the unrotated Euclidean screen. "
                + "For d=2k>0 the two independent marks translate by d and 2 in those units, giving the rectangular marked lattice. The algebraic lattice degenerates when d=0. "
                + "The square-section theorem above assumes 0<q<1 and lor(p,p)=−1. The normalized read uses u=1.")),
            Paragraph(Text(
                "The ambient formulas, inverse charts, both original return and faithfulness endpoints, and their boundary cases have scoped exact Lean checks by reuse at the pinned dev and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679, with Classical.choice, Quot.sound and propext as the transitive axiom set. "
                + "The original source statements and source-branch freeze record remain available at their submitted revision. "
                + "[Original statement record](https://github.com/the-omega-institute/trureturing/blob/635fb29061657fb96217037cd44096ebaa836be2/Golden/Frozen/state/D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedCuspHolonomy.lean.json)")),
            Paragraph(Text(
                "Actual carrier attachment remains open. For each actual marked cusp, identify its cyclic old-strip face incidences (degree 2k) and polar-double incidences, the oriented normals, and their matched face maps in one common chart Φ. "
                + "Writing G_old(k) and G_polar for the corresponding geometric return words, the required transport is Φ∘G_old(k)=M_(2k)(1,0)∘Φ and Φ∘G_polar=M_(2k)(0,1)∘Φ on that carrier. "
                + "Once identified, the nontrivial local returns exhibit the obstruction to single-valued development from seam compatibility alone. "
                + "The original author reports an incidence replay over 25 owners, 960 carrier sectors and 100 direct Lorentz basis-column comparisons. The replay and the written fixed-carrier geometric identification are unverified here. "
                + "Positive-angle realization, the global metric quotient and development, volume and general CFMP remain open in this application. "
                + "[Original replay report](https://github.com/the-omega-institute/trureturing/pull/42008) · "
                + "[Original fixed-carrier synthesis](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7481579688)")),
            Paragraph(Text(
                "Zhang’s independent sequel #42076 concerns an explicit nearby model on its own Light tuple. For each k>0 the two elliptic lifts fail to commute on the stated probe for all sufficiently small independent positive rates. "
                + "A complementary longitudinal boost commutes with every old winding at positive parameter, and at zero with Cayley parameter 2 gives the polar shift. "
                + "Both local words have joint marked limit P(2k+2,2k−2) with varying input, and the normalized speed ratio tends to 1/k for k>0 in the sequel’s coordinates. "
                + "Its finite-parameter results and cross-branch transport, including whether actual carrier seams realize the corrected gauge, belong to the distinct sequel. "
                + "[Sequel registration](https://github.com/the-omega-institute/trureturing/issues/39254#issuecomment-7544531128) · "
                + "[Sequel proof at its own head](https://github.com/the-omega-institute/trureturing/blob/3328b3a38c627d99480df9726b35db1e69c830d9/D5/S3/Geometry/Hyperideal/ProjectiveVolume/MarkedEllipticDegeneration.lean)"))));
}
