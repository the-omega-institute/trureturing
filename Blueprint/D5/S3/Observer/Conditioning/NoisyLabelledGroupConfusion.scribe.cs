using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class NoisyLabelledGroupConfusionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "When can two finite labelled signals explain exactly the same corrupted observation?",
        H("Common reports with bounded noise and grouped errors"),
        Blocks(
            Paragraph(Text("Each setting reports two real coordinates in a known order. For two candidate words, let δᵢ be their maximum absolute coordinate difference at setting i. A report has a common set of at most e known erasures. Each candidate can additionally disregard up to f arbitrary groups of its own choice. All other reported coordinates must lie within ε of that candidate. A value registered at an erased coordinate has no effect. Write C for existence of one such report and erasure set, and B for the count of groups with δᵢ>2ε.")),
            Describe.Lean(DescribeId.Create("noisy-labelled-group-confusion"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/NoisyLabelledGroupConfusion.common_iff_count"),
                H("The exact shared-report criterion"),
                StatementSource.FromAuthor(Disp(Seq(
                    F.Id("epsilon"), Sp, Ge, Sp, D(0), Sp, Implies, Sp, Open, F.Id("C"), Sp,
                    Leftrightarrow, Sp, F.Id("B"), Sp, Le, Sp, F.Id("e"), Plus, D(2), F.Id("f"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("If both candidates are normal at an unerased setting, their two predicted coordinates can differ by at most 2ε, by the triangle inequality through the common observation. Therefore every group counted by B belongs to the union of the erasure set and the two candidate-specific corruption sets. Counting that union yields the bound.")),
                    Paragraph(Text("Conversely, erase up to e of the over-threshold groups. Split the rest into two sets, each having size at most f. On groups corrupted only for the first candidate, report the second prediction; on groups corrupted only for the second, report the first prediction. At every remaining unerased group take the coordinatewise midpoint of the two predictions. There each candidate is within ε of the common report. The midpoint also works when δᵢ=2ε, explaining the strict inequality in the count.")),
                    Paragraph(Text("At ε=0 the criterion counts unequal labelled blocks. If different legal inputs of a particular sensor disagree in at least N−1 settings, common reports are impossible whenever 2f+e<N−1. With positive noise, the criterion gives the corresponding order-statistic test on the list of real block distances. It covers the empty menu and budgets exceeding the number of settings. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7357800841"))),
                DescribeRole.Theorem))));
}
