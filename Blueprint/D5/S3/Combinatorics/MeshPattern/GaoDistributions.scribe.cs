using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class GaoDistributionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/GaoDistributions.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/gaokitaevlili2026separablemesh");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact coefficients for separable mesh distributions.",
        H("Exact coefficients for separable mesh distributions"),
        Blocks(
            Node("gao-1-gaodistributions", "Finite histogram domain", "registeredDomain_spec",
                "For every positive size n, membership in the finite domain is equivalent to coefficient one at the unmarked state and total degree-one and degree-two masses n and n choose two."),
            Node("gao-2-gaodistributions", "Coefficient recurrence on finite domains", "signedHistogram_registered",
                "For each size n, sign and target vector, sum over every cut strictly between zero and n and the two finite vector domains. When the transition convolution produces the target vector, multiply the singleton or opposite-sign left histogram by the unrestricted right histogram."),
            Node("gao-3-gaodistributions", "Exact bivariate coefficient", "gaoCoefficient_eq_literal",
                "For every finite mask R and all natural numbers n and k, the recurrence coefficient equals zero at n equal to zero and otherwise equals the number of length-n permutations avoiding 2413 and 3142 with exactly k literal occurrences of the increasing mesh pattern with mask R."),
            Node("gao-4-gaodistributions", "Thirteen source representatives", "registered_coefficients",
                "For every index of the thirteen-mask table and every natural size n and occurrence count k, the recurrence is exactly the literal coefficient at the mask in that entry.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
