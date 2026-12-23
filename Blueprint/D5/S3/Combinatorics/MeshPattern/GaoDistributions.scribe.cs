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
            Paragraph(Text("For every size n, sign and target vector, the signed histogram sums over cuts i with 0 < i < n and vector pairs from the registered domains of sizes i and n − i. Each pair whose transition convolution equals the target contributes the sum of its left singleton and opposite-sign counts, multiplied by its unrestricted right count. Other pairs contribute zero. Both children have positive size, so the registered domains agree with the vector domains in the defining recurrence.")),
            Paragraph(Text("For either sign, the transition convolution of vectors in the registered domains of sizes i and j belongs to the registered domain of size i + j. Membership forces both sizes to be positive. The general convolution closure applies because the transition adds degrees at total degree at most two and is absent above two.")),
            Node("gao-3-gaodistributions", "Exact bivariate coefficient", "gaoCoefficient_eq_literal",
                "For every finite mask R and all natural numbers n and k, the recurrence coefficient equals zero at n equal to zero and otherwise equals the number of length-n permutations avoiding 2413 and 3142 with exactly k literal occurrences of the increasing mesh pattern with mask R."),
            Paragraph(Text("Apply the coefficient identity to each mask in the representative table to obtain its full bivariate distribution. The thirteen increasing representatives are S3, S4, S6, S7, S8, S15, S81, S85, S89, S93, S97, S101 and S109."))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
