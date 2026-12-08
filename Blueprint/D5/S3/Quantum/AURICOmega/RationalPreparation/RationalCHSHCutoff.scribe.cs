using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RationalPreparation;

internal sealed class RationalCHSHCutoffDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp squared planar CHSH score at a supplied integer hypotenuse cutoff.",
        H("Rational CHSH cutoff and Pell records"),
        Blocks(
            Describe.Lean(DescribeId.Create("rational-chsh-hypotenuse-cutoff"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/RationalPreparation/RationalCHSHCutoff.sharp_rational_chsh_cutoff"),
                H("The last allowed Pell rung attains the maximum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "In the positive primitive Pythagorean measurement family, the squared "
                        + "score at a triple (a,b,c) is the square of 2(a+b)/c. For any integer "
                        + "cutoff at least 5, the squared maximum is 8 minus 4 divided by the "
                        + "square of the last Pell hypotenuse within the cutoff.")),
                    Paragraph(Text(
                        "The Euclidean parameter pairs start at (2,1) and proceed from (m,n) "
                        + "to (2m+n,m). For a Pell pair, the two slopes with the same absolute "
                        + "normalized leg difference bound a unimodular cone. Any strict "
                        + "improvement requires positive integral coordinates in that cone. "
                        + "Their componentwise minimum is the next Pell pair. Its hypotenuse "
                        + "is therefore the first one at which the optimum can strictly increase.")),
                    Paragraph(Text(
                        "Pythagorean classification puts every allowed primitive triple in "
                        + "this parameterization, and the Pell legs differ by one. This gives "
                        + "an attaining primitive triple for each cutoff supplied to the model."))),
                DescribeRole.Theorem)),
        []));
}
