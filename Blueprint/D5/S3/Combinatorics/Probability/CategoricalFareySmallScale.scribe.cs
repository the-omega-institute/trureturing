using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalFareySmallScaleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareySmallScale", H("Exact small determinant scale lower certificates"), Blocks(
            Paragraph(Text("A finite collection of 613 checked gap blocks supplies the scale lower bounds for determinant caps four through thirty-five. Each block is either an interval forbidden by a consecutive denomination pair, or a singleton forbidden by a general coprime residue witness. The determinant-six scale ten is deliberately left to the actual geometric slice proof. No assertion of scale sufficiency or full universal scale classification is made here.")),
            Describe.Lean(DescribeId.Create("coprime-coin-residue-gap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.coprime_coin_residue_gap"),
                H("Coprime residue obstruction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A residue coefficient less than the modulus is the least possible nonnegative coefficient in that class. Coprime modular cancellation therefore obstructs every nonnegative representation if that coefficient's coin weight already exceeds the scale."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-cover-sound"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.smallCover_sound"),
                H("Sound mixed gap cover"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Induct on the actual checked intervals, each one ruling out every scale through its endpoint by the consecutive or coprime residue test. The terminal coverage condition excludes all integers below the target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-farey-scale-lower"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareySmallScale.small_farey_scale_lower"),
                H("Small determinant exact lower scale bounds"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each cap from four through thirty-five the concrete gap list is verified by ordinary kernel reduction. Every positive FareyPairScale is at least the stated threshold, or is the explicit determinant-six scale ten candidate."))), DescribeRole.Theorem)
        )));
}
