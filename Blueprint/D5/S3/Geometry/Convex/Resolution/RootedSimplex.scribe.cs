using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Convex.Resolution;

internal sealed class RootedSimplexDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Convex/Resolution/RootedSimplex.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exterior rooted support can use one fibre vertex, and every fibre point can replace that vertex.",
        H("Minimal convex supports and the replacement test"),
        Blocks(
            Paragraph(Text("Let E be a type in an arbitrary universe with an additive commutative group structure, a real "
                + "module structure and decidable equality. All point sets in this module are finite subsets of E. "
                + "Write hull(A) for the real convex hull of the set underlying A. The two extreme-point tests are "
                + "(T1) and (T2) in Theorem 29 of Cantone, Doignon, Giarlotta and Watson. [Published paper, p. "
                + "16](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i4p26/pdf/#page=16)")),
            Paragraph(Text("In the forward replacement proof, take a rooted support C meeting S. For each t in S, apply the "
                + "contrapositive of (T2) to the menu formed by the root, C ∖ S and t. Choosing t from C ∩ S first "
                + "forces C to contain only that fibre vertex by minimality. Conversely, if an outside extreme point "
                + "becomes generated after filling S, minimize its support in the enlarged set with the root "
                + "removed. A support missing S is already in the old menu. A support meeting S can replace its sole "
                + "fibre vertex by a point of the old menu, also contradicting extremeness.")),
            Describe.Lean(DescribeId.Create("extreme"),
                DeclarationHandle.Create(Module + "extreme"),
                H("Extreme points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite A and a point r, extreme(A,r) holds exactly when r lies in A and r lies outside hull(A "
                    + "∖ {r})."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("rooted-simplex"),
                DeclarationHandle.Create(Module + "RootedSimplex"),
                H("Rooted simplex"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite X and C and a point r, require r ∈ X, r ∉ C, C ⊆ X and r ∈ hull(C). For every c ∈ C "
                    + "require r ∉ hull(C ∖ {c})."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("rooted-simplex-affine-independent"),
                DeclarationHandle.Create(Module + "affineIndependent"),
                H("Affine independence of the support"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any rooted simplex (r,C) in X, the subtype inclusion from C to E is real-affinely "
                    + "independent. Carathéodory's deletion lemma would otherwise contradict minimality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rooted-simplex-positive-weights"),
                DeclarationHandle.Create(Module + "positive_weights"),
                H("Positive barycentric weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any rooted simplex (r,C) in X there exists a function w from E to ℝ with w(c) > 0 for every c "
                    + "∈ C, with sum of the weights over C equal to one and with sum of w(c) • c over C equal to r. A "
                    + "zero weight would permit a deletion."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-rooted-simplex"),
                DeclarationHandle.Create(Module + "exists_rootedSimplex"),
                H("Existence of a minimal support"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given r ∈ X, A ⊆ X, r ∉ A and r ∈ hull(A), there exists a finite C ⊆ A such that (r,C) is a "
                    + "rooted simplex in X. Choose a support of minimum cardinality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("t2"),
                DeclarationHandle.Create(Module + "T2"),
                H("Exterior extreme-point stability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite A ⊆ X with A ∩ S nonempty and every point r extreme in A with r ∉ S, the point r "
                    + "is extreme in A ∪ S."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("replacement"),
                DeclarationHandle.Create(Module + "Replacement"),
                H("Replacement of the sole fibre vertex"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every rooted simplex (r,C) in X with r ∉ S and C ∩ S nonempty, there exists s ∈ E with C ∩ S "
                    + "= {s}, and for every t ∈ S the root r lies in hull((C ∖ {s}) ∪ {t})."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("t2-iff-replacement"),
                DeclarationHandle.Create(Module + "t2_iff_replacement"),
                H("Geometric form of the exterior extreme-point test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all finite X and S with S ⊆ X, T2(X,S) holds if and only if Replacement(X,S) holds."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("t1"),
                DeclarationHandle.Create(Module + "T1"),
                H("Extreme points of the fibre trace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every finite A ⊆ X, if some s ∈ S is extreme in A, then every point r extreme in A ∩ S is "
                    + "extreme in A."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("internal"),
                DeclarationHandle.Create(Module + "Internal"),
                H("Internal rooted supports"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every rooted simplex (r,C) in X with r ∈ S, the entire support C lies in S."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("internal-implies-t1"),
                DeclarationHandle.Create(Module + "internal_implies_t1"),
                H("Internal supports imply the first extreme-point test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For all finite X and S, Internal(X,S) implies T1(X,S). Any support witnessing failure of "
                    + "extremeness in A would restrict to a support in A ∩ S by the internal test."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rooted-exchange"),
                DeclarationHandle.Create(Module + "rooted_exchange"),
                H("Subdivision by the root"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every rooted simplex (a,C) in X and every b ∈ hull(C), there exists t ∈ C such that b lies in "
                    + "hull((C ∖ {t}) ∪ {a}). Compare the weights of b with the positive weights of a and choose a "
                    + "smallest ratio, so the residual coefficient at t vanishes."))),
                DescribeRole.Theorem))));
}
