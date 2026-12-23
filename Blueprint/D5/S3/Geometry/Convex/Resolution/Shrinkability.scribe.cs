using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex.Resolution;

internal sealed class ShrinkabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/Resolution/Shrinkability.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every eligible fibre is characterized by its internal and external minimal convex supports.",
        H("Geometric characterization of shrinkable subsets"),
        Blocks(
            Paragraph(Text("Problem 47 of Cantone, Doignon, Giarlotta and Watson asks when a subset of a finite affine convex "
                + "geometry is shrinkable. Definition 25 requires a fibre with at least two points in a resolution "
                + "with at least two base points. Theorems 26 and 29 give closed-set and extreme-point criteria, and "
                + "Proposition 49 gives a proper-face formulation of (T1). The rooted-support criterion below "
                + "addresses the geometric test by real convex-hull membership. [Published paper, pp. 12–16 and "
                + "26–28](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=26) "
                + "[Problem and proof "
                + "discussion](https://github.com/the-omega-institute/trureturing/issues/37147#issuecomment-7302016048)")),
            Paragraph(Text("Let E be an arbitrary-universe additive commutative group and real module with decidable "
                + "equality. All point sets are finite subsets of E. For the resolution theorems, B is an "
                + "independently universe-polymorphic label type with decidable equality, R is a resolution of X "
                + "with label type B, Y is its base ground, and Fᵦ is its fibre at b. The two tests `Internal` and "
                + "`Replacement` quantify over every r ∈ X and every inclusion-minimal convex support C ⊆ X with r ∉ "
                + "C. They require C ⊆ S when r ∈ S, and when r ∉ S and C meets S they require C ∩ S = {s} and r ∈ "
                + "hull((C ∖ {s}) ∪ {t}) for every t ∈ S. These tests use all affine dependency sizes, including "
                + "lower-dimensional supports. Translating an affine point configuration by a choice of origin "
                + "preserves the real convex-hull relations used here.")),
            Describe.Lean(DescribeId.Create("internal-closure-identity"),
                DeclarationHandle.Create(Module + "internal_closure_identity"),
                H("Closure restricted to the fibre"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all finite X, S and A with S ⊆ X, A ⊆ X and Internal(X,S), close(X,A) ∩ S = close(S,A ∩ S). "
                    + "Choose a minimal support for each newly generated point in S and apply the internal condition."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("collapse"),
                DeclarationHandle.Create(Module + "collapse"),
                H("Collapse to a representative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any point type E with decidable equality, finite S and points s and x, collapse(S,s,x) is s "
                    + "when x ∈ S and x otherwise."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projection"),
                DeclarationHandle.Create(Module + "projection"),
                H("Projection of a finite set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any point type E with decidable equality, finite S and A and point s, projection(S,s,A) is "
                    + "the finite image of A under collapse(S,s,−)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mem-projection"),
                DeclarationHandle.Create(Module + "mem_projection"),
                H("Membership in the collapsed image"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite S and A, s ∈ S and point x, membership in projection(S,s,A) is equivalent to "
                    + "either x ∈ A ∖ S or both x = s and A ∩ S is nonempty."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("projection-subset"),
                DeclarationHandle.Create(Module + "projection_subset"),
                H("Projected subsets lie in the collapsed ground"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite X, S and A with s ∈ S and A ⊆ X, projection(S,s,A) ⊆ (X ∖ S) ∪ {s}."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("representative-extreme"),
                DeclarationHandle.Create(Module + "representative_extreme"),
                H("The representative is extreme in the base"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite S ⊆ X, s ∈ S and Internal(X,S), s is extreme in (X ∖ S) ∪ {s}. A support for s in "
                    + "X ∖ S would have to be contained in S."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("external-closure-identity"),
                DeclarationHandle.Create(Module + "external_closure_identity"),
                H("Closure away from the fibre"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all finite X, S and A with S ⊆ X, A ⊆ X, s ∈ S and Replacement(X,S), close(X,A) ∖ S = close(X "
                    + "∖ S,projection(S,s,A)). The replacement equivalence allows an occupied trace and the single "
                    + "representative to generate the same outside points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("canonical-fibre"),
                DeclarationHandle.Create(Module + "canonical_fibre"),
                H("Fibre at the representative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For S ⊆ X and s ∈ S, the fibre of collapse(S,s,−) at s equals S."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("canonical-other-fibre"),
                DeclarationHandle.Create(Module + "canonical_other_fibre"),
                H("Other fibres have at most one point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For s ∈ S and b ≠ s, the fibre of collapse(S,s,−) at b is contained in {b}."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("close-on-subsingleton"),
                DeclarationHandle.Create(Module + "close_on_subsingleton"),
                H("Closure on a subsingleton ground"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite F ⊆ {b} and A ⊆ F, close(F,A) = A."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("canonical-projection-ground"),
                DeclarationHandle.Create(Module + "canonical_projection_ground"),
                H("The entire collapsed ground"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite S ⊆ X and s ∈ S, the image of X under collapse(S,s,−) equals (X ∖ S) ∪ {s}."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("canonical-resolution"),
                DeclarationHandle.Create(Module + "canonical_resolution"),
                H("Constructing the resolution at any representative"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For S ⊆ X, s ∈ S, Internal(X,S) and Replacement(X,S), construct Resolution(X,E) with base (X ∖ S) "
                    + "∪ {s} and the collapse map. Its base and every fibre use induced affine geometry. The closure "
                    + "identities give closedness exactly from the base image and fibre traces. Extremeness of s "
                    + "persists on base subsets containing it, and each other occupied fibre is a singleton, so full "
                    + "occupancy holds over every non-extreme projected label."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("resolution-nonsingleton-fibre-extreme"),
                DeclarationHandle.Create(Module + "nonsingleton_fibre_extreme"),
                H("A nontrivial fibre lies over an extreme label"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For b ∈ Y with |Fᵦ| > 1, b ∉ cl(Y ∖ {b}). If b were generated by other labels,"
                    + " choose two different fibre points a and c, and take a minimal convex support C for a"
                    + " outside the fibre. The closure over the image of C contains the whole fibre. Rooted"
                    + " exchange then puts c in the hull of (C ∖ {t}) ∪ {a} for some t ∈ C. Minimality for a"
                    + " makes b extreme in the image of this new set and in its base closure. The closed"
                    + " pullback with trace {a} over b contains (C ∖ {t}) ∪ {a} and excludes c, a contradiction."
                    + " [Published paper, Theorem 43, p. 24](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=24)"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-internal-of-extreme-fibre"),
                DeclarationHandle.Create(Module + "internal_of_extreme_fibre"),
                H("An extreme fibre contains the supports of its roots"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For b ∈ Y with b ∉ cl(Y ∖ {b}), Internal(X,Fᵦ) holds. For a rooted support of a point in that "
                    + "fibre, extremeness forces the support to meet the fibre. Take the closed fibre trace generated by "
                    + "the intersection and retain only that trace over b in the pullback of Y. The resulting closed set "
                    + "contains the root. The fibre trace of close(X,C ∩ Fᵦ) contains the closure of C ∩ Fᵦ in the fibre. Thus C ∩ Fᵦ already supports the root, and minimality gives C ⊆ Fᵦ."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-necessary"),
                DeclarationHandle.Create(Module + "necessary"),
                H("Both support tests are necessary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For b ∈ Y with |Fᵦ| > 1, both Internal(X,Fᵦ) and Replacement(X,Fᵦ) hold. Apply the extreme-fibre "
                    + "result and the exterior replacement equivalence."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shrinkable"),
                DeclarationHandle.Create(Module + "Shrinkable"),
                H("Shrinkable subset"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite X and S in E : Type u, Shrinkable(X,S) means there exist B : Type u, an instance "
                    + "of decidable equality on B, a resolution R of X over B, and b ∈ R.Y with |R.Y| > 1, Fᵦ = S and "
                    + "|S| > 1."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("shrinkable-iff-internal-replacement"),
                DeclarationHandle.Create(Module + "shrinkable_iff_internal_replacement"),
                H("Characterization in the eligible size range"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Convexity/cantone2021resolutions")),
                Blocks(Paragraph(Text("For all finite X and S with S ⊆ X, 1 < |S| and |S| < |X|, Shrinkable(X,S) is equivalent to "
                    + "Internal(X,S) and Replacement(X,S). The reverse implication chooses any s ∈ S and constructs an "
                    + "affine base with at least two points because X ∖ S is nonempty."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shrinkable-iff"),
                DeclarationHandle.Create(Module + "shrinkable_iff"),
                H("Characterization including eligibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all finite X and S, Shrinkable(X,S) is equivalent to the conjunction of S ⊆ X, 1 < |S|, |S| < "
                    + "|X|, Internal(X,S) and Replacement(X,S). The forward direction derives the size bounds from the "
                    + "two nontriviality requirements and surjectivity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("resolution-shrinkable-of-fibre"),
                DeclarationHandle.Create(Module + "shrinkable_of_fibre"),
                H("An arbitrary label universe yields shrinkability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given a resolution of X with a label type B in any universe, b ∈ Y, |Y| > 1 and |Fᵦ| > 1, "
                    + "Shrinkable(X,Fᵦ) holds. The proof first obtains the two support tests and then constructs a "
                    + "resolution labelled in E, supplying the required same-universe witness."))),
                DescribeRole.Theorem))));
}
