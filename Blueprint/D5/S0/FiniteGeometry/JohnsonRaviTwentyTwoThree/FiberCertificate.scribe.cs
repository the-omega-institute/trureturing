using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyTwoThree;

internal sealed class JohnsonRaviTwentyTwoThreeFiberCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/FiberCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint occupancy bounds for twenty-three shifts", H("Joint occupancy bounds for twenty-three shifts"),
        Blocks(
            Claim("large_joint_unique", "The unique partial occupancy at large residues",
                "Let 10 ≤ r ≤ 13 and take a marked row (s, r, q, f, allowed). "
                + "For a finite index set I suppose every indexed occupancy triple lies in allowed, the sum of their sizes modulo 27 equals r, and their summed spreads equal f. "
                + "Exactly one indexed fiber is partial. Its size is r, or 67 when r = 13. Every other indexed fiber has size 0 or 81. "
                + "The nonzero residue forces a partial fiber, and marked-row membership makes any partial fiber consume the entire spread budget f, which forces uniqueness."),
            Claim("marked_from_aggregate", "Allowed slice occupancies in a marked row",
                "Let s be one of 7, 9, 11, 13, 15, 17 and let (s, r, q, f, allowed) be a marked row. "
                + "Suppose the occupancy residues sum to r modulo 27, the spreads sum to f ≤ 8, and the local horizontal bounds sum to at most H. "
                + "Require the prefix budget H ≤ (s − 1)q and the strict-violation budget H + (23 − s)q + 2 ≤ deficit23(r). "
                + "For any selected j in I whose slice sizes satisfy a(j) ≤ b(j) ≤ c(j), the triple (a(j), b(j), c(j)) belongs to allowed."))));

    private static DocumentBlock.Describe Claim(string name, string title, string explanation) =>
        Describe.Lean(DescribeId.Create("johnson-ravi-22-23-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
