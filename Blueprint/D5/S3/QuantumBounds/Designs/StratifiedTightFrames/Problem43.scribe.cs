using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.StratifiedTightFrames;

internal sealed class StratifiedTightFramesProblem43Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumBounds/brinkley2026incoherent");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every N ≥ D > 1, one positive threshold works for both real and complex stratified unit norm tight frames.",
        H("Eventual existence of stratified unit norm tight frames"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("stratified-tight-frames-definition-32"),
                DeclarationHandle.Create(Prefix + "Definition32"),
                H("The vector conditions of Definition 3.2"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Definition 3.2 uses R positive layers and N positive vector labels in dimension D > 0. Each layer has unit vectors and a positive tight frame bound for the sum of squared analysis coefficients. One nonnegative constant is the mean squared absolute inner product for every ordered pair of distinct labels. The coordinate representation uses the same Fin R and Fin N labels for both fields."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("stratified-tight-frames-problem-43"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A common threshold over the real and complex fields"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Problem 4.3 of Incoherent filter banks (arXiv:2610.05302v1, printed p. 24) asks for eventual existence for each field and every N ≥ D > 1. The theorem gives a single positive R₀ for both fields. For each R ≥ R₀ it gives exactly R layers of N labeled vectors over each field with pair average (N − D)/(D(N − 1)), the value in Theorem 4.1(a), printed p. 21.")),
                    Paragraph(Text("Repeating an orthonormal basis or regular simplex gives threshold one when N equals D or D + 1. In the half range D ≤ N − D, real Givens rotations balance the column energies of orthonormal rows. A real UNTF of size N − D and an orthonormal basis give a compact, path-connected family of N-vector frames invariant under relabeling. Every permutation orbit of the centered squared Gram entries sums to zero. The finite list of orbits of a spanning family supplies a zero-sum design at each sufficiently large count via continuous rounding and the sphere obstruction. The Naimark complement covers the remaining dimensions at the same layer count. Entrywise complexification preserves the squared Gram entries.")),
                    Paragraph(Text("Cahill, Mixon and Strawn, Connectivity and irreducibility of algebraic varieties of finite unit norm tight frames, Theorems 1.1–1.2, and Kane, Small designs for path-connected spaces and path-connected homogeneous spaces, Theorem 4, give a separate quantitative route. Row-sum relations imply that max(1, (binomial(N,2) − N − 1) N! + 1) suffices in the general case. The Lean theorem certifies the existential threshold using the compact invariant family and continuous rounding."))),
                DescribeRole.Theorem))));
}
