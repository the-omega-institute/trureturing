using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.LeeYang;

internal sealed class PhysicalPathBoundaryDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/LeeYang/PhysicalPathBoundary.";
    private static readonly LibraryNoteRef Completion =
        LibraryNoteRef.Create("D5/L/Zeros/lalinsmyth2013unimodularity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A disk-stable real seed admits a strictly higher reciprocal completion with unit-circle zeros.",
        H("Reciprocal completion of a disk-stable seed"),
        Blocks(
            Describe.Lean(DescribeId.Create("reciprocal-norm-comparison"),
                DeclarationHandle.Create(Prefix + "reciprocal_norm_comparison"),
                H("Comparison with reciprocal evaluation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Completion),
                Blocks(Paragraph(Text("Let p be a real polynomial with no complex zero "
                    + "of norm less than one. For every nonzero z of norm at most one, "
                    + "the norm of p(1/z), multiplied by the norm of z to the degree of p, "
                    + "is at most the norm of p(z). The comparison includes roots of p "
                    + "on the unit circle.")),
                    Paragraph(Text("For every root a, its norm is at least one. The difference "
                    + "between the squared norms of conjugate(z)-a and 1-az is "
                    + "(norm(a)^2-1)(1-norm(z)^2), which is nonnegative. Multiply these "
                    + "inequalities over the root multiset, retaining multiplicity. "
                    + "Complex factorization supplies the leading-coefficient factor, and "
                    + "real coefficients identify the norms at z and its conjugate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reciprocal-completion"),
                DeclarationHandle.Create(Prefix + "reciprocal_completion"),
                H("All completion zeros lie on the circle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Completion),
                Blocks(Paragraph(Text("Let p have real coefficients and no zero in the open "
                    + "unit disk, which also forces a nonzero constant coefficient. "
                    + "If the natural number M strictly "
                    + "exceeds its degree, every complex solution of "
                    + "p(z)+z^M p(1/z)=0 has norm one. This is the real reciprocal form of "
                    + "Theorem 1 in the cited work, obtained by reversing the seed.")),
                    Paragraph(Text("Inside the disk the preceding norm comparison and the "
                    + "strict factor norm(z)^(M-degree(p)) exclude cancellation. At zero "
                    + "the nonzero constant coefficient excludes a root. The completion "
                    + "equation transports any nonzero root to its inverse, so an "
                    + "outside root would produce an inside root. The positive split "
                    + "sequence theorem supplies a concrete seed and identifies this "
                    + "completion with the boundary-path expression."))),
                DescribeRole.Theorem))));
}
