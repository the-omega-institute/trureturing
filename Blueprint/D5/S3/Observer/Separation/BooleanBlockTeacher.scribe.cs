using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class BooleanBlockTeacherDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/BooleanBlockTeacher.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An immediate row hint supports shortest correction of a Boolean block-table target. Its sharp alphabet size depends on whether the current correct label is available.",
        H("Teacher hints for Boolean block-table correction"),
        Blocks(
            Describe.Lean(DescribeId.Create("boolean-block-hint-threshold"),
                DeclarationHandle.Create(Owner + "hint_thresholds"), H("Exact hint alphabet sizes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use a full Cartesian product of m finite hidden blocks with at least two input values per block, and n ≥ 1 output tables reading all hidden bits. On an erroneous query the only action is to flip one previously visited row. A deterministic student already knows the current tables and query. For each initial state and realizable target, the teacher may choose a nearest representation and keep it fixed before the first query. With only the error visible the least alphabet size is m + n. With the correct output label available separately it is m + 1. Zero hidden blocks are allowed.")),
                    Paragraph(Text("The teacher names a visited row that differs from the fixed destination. With the correct label, the teacher can name a differing hidden row when one exists. Otherwise one common output flag lets the student choose a differing output bit using the label.")),
                    Paragraph(Text("For the lower bound, fix all hidden bits initially false. Let one output detect a nonzero hidden address and let the others be false. At one prescribed first query, each visited row flipped alone gives a distinct target function. Any shortest correction to that target must use its unique one-edit action. All these targets share the error observation. The hidden flips and the distinguished output flip also share the same correct label. A singleton block can make a hidden flip and an output flip realize the same full target, so the distinct-target lower bound uses two input values in each block."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-block-shortest-correction"),
                DeclarationHandle.Create(Owner + "shortest_correction"), H("A fixed nearest destination gives a shortest correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For finite tables and any realizable target, choose a nearest representation and keep it fixed. Correct queries make no change. Each erroneous query has an old visited row that differs from the destination. Flipping it reduces the remaining row distance by one.")),
                    Paragraph(Text("The potential reaches a minimum along the actual schedule and the state then stops changing. If any query were still wrong, its recurrence would force a further decrease. Thus persistent error recurrence suffices to reach the target. At a correct state the edit count equals the initial minimum distance, which is a lower bound on the total row changes along any path to a correct state."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-block-first-allowance"),
                DeclarationHandle.Create(Owner + "fits_allowance_iff"), H("Row allowance after a prescribed first flip"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The cost is one flip at the old visited address followed by the least whole-table distance to a realization of the target. Every first move costs at most two more than the nearest distance. Below two extra edits, the selected old row must differ in a realization whose original distance fits the budget. With zero allowance this is exactly a move toward a nearest realization. This bound describes the distance after the first flip. Once the completion is known, shortest correction applies under the recurrence assumption."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-block-withheld-pair-one"),
                DeclarationHandle.Create(Owner + "withheld_pair_allowance"), H("A withheld point can separate the nearest first moves"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Given any prescribed first query and withheld point that differ on one coordinate, with a nonempty finite output family, there are two realizable targets that agree everywhere except the withheld point. The initial prediction at the first query disagrees with their common label. A move toward any nearest realization of one target cannot move toward any nearest realization of the other. A common first move exists with exactly one extra edit of allowance.")),
                    Paragraph(Text("The initial prediction is supported on the withheld point and the queried point. One nearest target removes both labels and the other removes only the queried label. After the hidden flip that removes the queried label, one further output edit can remove the remaining spike."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("boolean-block-withheld-pair-two"),
                DeclarationHandle.Create(Owner + "withheld_pair_sharp_two"), H("Two extra edits can be necessary"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For one hidden block of even size at least four and at least two output bits, there are two realizable completions of a single withheld label for which the smallest common first-move allowance at an erroneous visible query is two.")),
                    Paragraph(Text("Each completion has two possible bit orientations. The chosen nearest orientations are opposite, and the other orientation of either target costs two extra edits before any flip. The nearest realizations require different first moves. This two-completion example makes the universal allowance for all completions sharp."))),
                DescribeRole.Theorem)),
        []));
}
