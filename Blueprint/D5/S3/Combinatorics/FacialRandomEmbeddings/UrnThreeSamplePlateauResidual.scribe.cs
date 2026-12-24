using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;

internal sealed class UrnThreeSamplePlateauResidualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact intervening plateaus and rational chord deletion",
        H("Exact intervening plateaus and rational chord deletion"), Blocks(
            Describe.Lean(DescribeId.Create("urn-rational-delete"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.delete_uniform"),
                H("The scaled urn row obeys the rational polynomial deletion identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any rational n > 3 and rational k, the polynomially normalized row is the k/n blend of the adjacent rows at n−1. This algebraic identity extends the physical interior integer deletion result, without asserting probabilities for nonphysical coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("urn-three-intervening-plateaus"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.three_intervening_plateaus"),
                H("Three exact intervening Pell knots attain consecutive rational urn optima"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At upper lengths 54707, 769285, and 8255227, the existing strong plateau theorem and literal integer knot identities produce a shared probability law optimal for both consecutive rational urn hulls. No claim of exhaustive consecutive plateaus or physical signed-necklace transport is made."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("urn-exact-chord-tv-gap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSamplePlateauResidual.exact_chord_tv_gap"),
                H("The exact total-variation gap is the chord slack of the starting law"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two mass-one count laws matching the target zero and one coordinates and nonnegative third coordinates, with slope S > 1 and the improved law on the zero-slack supporting face, the exact TV difference equals minus the chord evaluation of the starting law. This is a count-law identity under the displayed premises, not an analytic gap distribution theorem."))), DescribeRole.Theorem))));
}
