using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class FixedBlockTeachingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/FixedBlockTeaching.";
    private static LibraryNoteRef TeachingSource =>
        LibraryNoteRef.Create("D5/L/ConceptDynamics/goldmankearns1995teaching");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fully sensitive fixed-block Boolean compositions have sharp teaching and adaptive point-query budgets.",
        H("Teaching Fully Sensitive Fixed-Block Boolean Compositions"),
        Blocks(
            Paragraph(Text("Fix the input block labels and use the full Cartesian product. The candidate functions are the realized functions of FixedBlockBoolean, with one Boolean readout from each block and one outer output table.")),
            Entry("fixed-block-full-sensitivity", "FullySensitive", "Full block sensitivity",
                "Each block can change the result in some pair of assignments that agree at all other blocks."),
            Describe.Lean(DescribeId.Create("fixed-block-teaching-set"),
                DeclarationHandle.Create(Owner + "Teaches"), H("Unique consistency from point labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(TeachingSource),
                Blocks(Paragraph(Text("For a target function F and a predicate P selecting the admissible candidates, the sample teaches F when every P-candidate agreeing with F at every sampled point equals F as a whole function. The sample may depend on the target."))),
                DescribeRole.Definition),
            Entry("fixed-block-teaching-budget-value", "teachingBudget", "The teaching budget",
                "For a finite index I and finite blocks X i, add 2^|I| to the sum over i of |X i| minus two, using natural subtraction in each summand."),
            Theorem("fixed-block-teaching-upper", "teaching_upper", "A sample for every fully sensitive target",
                "For finite I and finite input blocks, each fully sensitive target has a teaching sample of size at most teachingBudget. The output type is arbitrary and the candidates range over all realized functions.",
                "Each active block has two contextual classes. Choose a representative for each and query their full cube. For each block choose a sensitive edge of the target outer table and query the nonrepresentative values at that edge context. Agreement at the edge endpoints forces any consistent candidate to distinguish the two representatives. Every additional queried value is thereby assigned to the same class in the candidate and target. The cube labels then give equal outputs at any input."),
            Theorem("fixed-block-teaching-exact", "teaching_budget_iff", "Exact worst-case teaching dimension",
                "Suppose I and every input block are finite, every block has at least two values, and the output type has three distinct labels. Every fully sensitive target has a teaching set of size at most n within the fully sensitive class exactly when teachingBudget is at most n.",
                "For the lower bound take a function that is nondefault only at one distinguished assignment. A different nondefault value forces that point. Every single-block deviation point can be changed on its own in a fully sensitive competitor, by widening the distinguished class if another block value remains, or by changing that single outer entry in a binary block. Every other deviation mask must also be represented, since changing its outer label preserves the sensitive edges through the distinguished assignment. Choose one sampled point for each mask, using the designated representative deviation on single-block masks. All nonrepresentative single-block deviations are forced in addition. The resulting distinct sample points have the claimed count. With only two output labels, one block with two inputs has two fully sensitive functions and a single label distinguishes them. This shows where the three-label hypothesis is needed for the general teaching lower bound."),
            Theorem("fixed-block-adaptive-exact", "adaptive_budget_iff", "Exact worst-case adaptive point-query budget",
                "Let I and every input block be finite, give each block at least two values, and choose three distinct output labels. A deterministic passive protocol identifies every fully sensitive function with at most n actual point evaluations exactly when the full product has at most n points. The transcript contains both the queried points and their observed labels.",
                "Exhaustive point reads are sufficient. For the lower bound each point can carry either of two nondefault singleton labels with the same default elsewhere. Induct on the protocol and the set of still-possible locations. A query removes at most one location before both options at every surviving location follow the default-answer branch. The budget is taken only over actual class members. The proof also covers stopping and repeated queries. With an empty block index the input space has one point, and both exact budgets are one."))));

    private static DocumentBlock Entry(string id, string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement))), DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
