using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.TwoColorPartition;

internal sealed class OmegaOddModFourDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/TwoColorPartition/OmegaOddModFour.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/banerjee2026congruence");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coefficient of degree 8n+4 in q times the mock theta function omega is divisible by four for every natural number n.",
        H("A congruence for the shifted mock theta series"),
        Blocks(
            Node("omega-odd-coeff", "Finite coefficient extraction", "omegaCoeff",
                "Sum over i from zero through N. Take the coefficient of degree N in q raised to 2i(i+1)+1 divided by the squared product of one minus q raised to 2j+1 over j from zero through i.",
                DescribeRole.Definition),
            Node("omega-odd-congruence", "Divisibility by four", "result",
                "For every natural number n, four divides omegaCoeff at 8n+4. This gives the mock theta contribution required by Banerjee, Bringmann and El Bachraoui in their proof of Theorem 1.4. Watson’s expansion and the triangular number identity of Gauss reduce the divisibility claim to one for an auxiliary coefficient congruent to twice a count modulo four. The counted terms correspond to odd integer triples with a positive first coordinate a, with a less than d+b and with ad plus the square of b equal to 4(2n+1). A fixed-point-free involution makes the count even.",
                DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
