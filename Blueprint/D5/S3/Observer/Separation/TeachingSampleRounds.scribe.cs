using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class TeachingSampleRoundsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/TeachingSampleRounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite nonempty teaching sample characterizes correction in complete rounds toward any fixed nearest realization.",
        H("Exact correction by complete teaching-sample rounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("teaches-iff-round-correction"),
                DeclarationHandle.Create(Owner + "teaches_iff_round_correction"),
                H("Teaching is equivalent to universal finite-round correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a realized target on a finite Boolean block product and a nonempty finite sample. Each round visits every sample point at least once and queries only points in the sample. From any starting table, fix any nearest realization of the target before the run. On each wrong answer, allow any legal old-address flip toward that realization, and leave correct answers idle.")),
                    Paragraph(Text("The sample teaches the target among all realized functions exactly when every such run is correct on the whole domain by the end of d rounds and has made exactly d row edits there, where d is the initial nearest row distance. This includes d equal to zero. It is equivalent to requiring eventual correctness for every such run.")),
                    Paragraph(Text("Each erroneous step spends one unit of the remaining distance. A round with no distance drop holds its state throughout, so its unchanged prediction agrees on every sampled point. If the sample teaches, this implies full correctness. Nearestness and the path cost lower bound then force the remaining distance to be zero. Otherwise each complete round decreases the remaining distance by at least one.")),
                    Paragraph(Text("Conversely, if a realized function differs from the target while agreeing on the sample, start from any table realizing that function and fix a nearest target realization. Cycling through a finite enumeration of the nonempty sample admits a constant run, contradicting eventual full correctness."))),
                DescribeRole.Theorem)),
        []));
}
