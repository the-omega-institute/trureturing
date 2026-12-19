using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class OrderThreeReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/OrderThreeReadout";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative third turns after a native preparation.", H("Relative third turns after a native preparation"), Blocks(
            Describe.Lean(DescribeId.Create("hurwitz-relative-third-turn-depth-optimum"),
                DeclarationHandle.Create(Owner + ".word_native_third_turn_pair_optimum"),
                H("A relative third turn leaves the depth optimum unchanged"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The additional conjugation output has the same conditional law at both depths. Its fibers contain equal numbers of right labels in the three residue classes. The optimal success remains 1/2 + p(2-3p)/4."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hurwitz-single-native-depth-optimum"),
                DeclarationHandle.Create(Owner + ".word_native_single_optimum"),
                H("One native input at any phase"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The change of frame and the first output alone attain 1/2 + p(2-3p)/4. When the comparison depth is two, the value is 9/16."))),
                DescribeRole.Theorem))));
}
