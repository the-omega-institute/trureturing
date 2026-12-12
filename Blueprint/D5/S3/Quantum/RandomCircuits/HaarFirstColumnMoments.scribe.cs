using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.RandomCircuits;

internal sealed class HaarFirstColumnMomentsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/RandomCircuits/HaarFirstColumnMoments.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first column of a normalized Haar unitary has explicit second and fourth moments.",
        H("Moments of the first Haar column"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("haar-first-column-fourth"),
                DeclarationHandle.Create(Owner + "firstColumn_fourthMoment"),
                H("Fourth moment of four column entries"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let d be a positive natural number and let i, j, k, and l range over Fin d. " +
                    "For a unitary U on Fin d, take its entries in column zero, conjugate the entries at rows i and k, " +
                    "and multiply by the entries at rows j and l. Its average under normalized Haar measure " +
                    "is the sum of the indicators for i = j and k = l, and for i = l and k = j, " +
                    "divided by d(d + 1) in the complex numbers. " +
                    "Polarize the two-copy pure-state quadratic identity and evaluate it on two matrix units."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("haar-first-column-second"),
                DeclarationHandle.Create(Owner + "firstColumn_secondMoment"),
                H("Second moment of two column entries"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let d be a positive natural number and let i and j range over Fin d. " +
                    "For a unitary U on Fin d, multiply the conjugate of its entry at row i, column zero, " +
                    "by its entry at row j, column zero. Its average under normalized Haar measure " +
                    "is the indicator for i = j divided by d in the complex numbers. Contract the same " +
                    "mixed trace identity with the identity matrix and use that the column projector squares to itself."))),
                DescribeRole.Theorem))));
}
