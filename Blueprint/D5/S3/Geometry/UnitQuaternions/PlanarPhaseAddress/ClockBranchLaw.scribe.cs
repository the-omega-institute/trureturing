using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class AngularClockBranchLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/ClockBranchLaw.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026angularclockmixture");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three labelled preparations of signed zero clocks",
        H("The three labelled preparations of signed zero clocks"),
        Blocks(
            Result("labelled-clock-pairs", "labelled_branch_laws", "The clock law records each chosen branch",
                "The direct and conjugate slices pair the common draw with itself and its negative. The redraw slice has the product law. The label stays recorded when the redraw happens to match either pair."),
            Result("labelled-first-draw", "labelled_first_draw", "Each branch uses the same first-draw law",
                "The first ordinate in each labelled slice has the full signed law multiplied by the branch weight. Setting the ordinate event to the full space recovers the branch weights."),
            Result("labelled-clock-normalization", "labelled_law_normalized", "The labelled clock law is normalized",
                "When the branch weights sum to one, the joint law has total probability one."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
