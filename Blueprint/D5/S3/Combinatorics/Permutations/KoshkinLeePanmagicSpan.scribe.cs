using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class KoshkinLeePanmagicSpanDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutations/KoshkinLeePanmagicSpan.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/koshkinlee2025panmagic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The affine panmagic span fills the real panmagic space exactly at prime Pólya orders.",
        H("The affine panmagic rank"),
        Blocks(
            Node("claim", "Affirmative affine alternative", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "Koshkin and Lee ask in Section 8 (arXiv PDF page 16) whether this is possible. “it is a priori possible that panmagic permutation matrices (or already affine ones) span the entire space of panmagic squares for Polya n. Do they?” The affine clause is encoded over the reals. For each order n greater than one and divisible by neither 2 nor 3, a real matrix belongs to the span of the affine panmagic permutation matrices if and only if it has one common sum along all rows, all columns and both toroidal diagonal families. The matrix of a permutation sends the jth basis vector to the basis vector indexed by its image."),
            Node("affine_span_rank_formula", "Rank over the reals", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                "For every Pólya order n, the real dimension of the affine span is the product of the local factors over the prime powers exactly dividing n. The local factor for p to the power e is one plus (p minus one) times (p minus three) times the sum of p to the power 2j over 0 ≤ j < e. Fourier inversion over the intercept identifies the span with the modes whose column frequency equals minus the slope times the row frequency. At each prime power the count separates the zero frequency and the successive valuations of the row frequency. The Chinese remainder theorem multiplies the local counts."),
            Node("affine_spans_iff_prime", "Prime-order characterization", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                "For every Pólya order n, the affine span equals the real panmagic space if and only if n is prime. The full space permits the zero pair and pairs for which both frequencies, their sum and their difference are nonzero. Over a prime residue field every allowed nonzero pair gives a slope with both neighbors invertible. In a composite order the frequency pair with row frequency 1 and column frequency the least prime divisor requires a nonunit slope."),
            Describe.Lean(
                DescribeId.Create("koshkin-lee-panmagic-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Order 25 refutes the affine alternative"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The affine rank at order 25 is 209. The real panmagic space has dimension 529. The question about the span of all panmagic permutations is separate."))),
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(
        string declaration, string title, DescribeRole role, AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create("koshkin-lee-panmagic-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + declaration), H(title), StatementSource.WithoutFormula(),
            provenance, Blocks(Paragraph(Text(prose))), role);
}
