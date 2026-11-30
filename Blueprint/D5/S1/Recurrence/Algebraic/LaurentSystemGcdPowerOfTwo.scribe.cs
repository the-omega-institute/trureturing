using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Algebraic;

internal sealed class LaurentSystemGcdPowerOfTwoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Algebraic/LaurentSystemGcdPowerOfTwo.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The forward rational orbit of Svinin's coupled recurrence.",
        H("Svinin's Section 6 recurrence"),
        Blocks(
            Node("IsSourcePair", "The source equations",
                "Both sequences are positive rationals at every natural index. Their initial triples "
                + "are (1, 1, 2) and (1, 1, 3). Equation (0.2) reads "
                + "x(n)y(n+3) = 4x(n+1)y(n+2) + 2x(n+2)y(n+1) and "
                + "y(n)x(n+3) = 4y(n+1)x(n+2) + y(n+2)x(n+1)."),
            Node("g", "The gcd of the reduced numerators",
                "Take the natural gcd of the absolute values of the reduced numerators. "
                + "For integer-valued arguments this is the ordinary integer gcd."),
            Node("claim", "The forward gcd assertion",
                "A positive source pair exists. For every positive source pair, both reduced "
                + "denominators are one at every natural index. There is a natural exponent "
                + "sequence whose powers of two equal the gcd at every index and whose "
                + "adjacent exponents satisfy e(n) ≤ e(n+1), including at zero."),
            Paragraph(Text("The positive orbit is constructed by dividing each update by its positive "
                + "leading term. Its ratio x(n)y(n+1)/(y(n)x(n+1)) takes initial values 1 and 3/2 "
                + "and preserves Svinin's rational first integral at 39/2. Each component satisfies "
                + "z(n)z(n+5) = 87z(n+2)z(n+3) + 14z(n+1)z(n+4). The corresponding initial "
                + "Hone–Swart invariant is 39/2 for both components.")))));

    private static DocumentBlock Node(string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create("svinin-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), DescribeRole.Definition);
}
