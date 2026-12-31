using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics;

internal sealed class OneBitAnswerDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/StatisticalMechanics/OneBitAnswer.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Entropy/merhav2026individualwork");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed finite cascade answers the finite-time memory question affirmatively.",
        H("Memory and worst-case redundancy in finite-time information engines"),
        Blocks(
            Paragraph(Text(
                "Merhav asks after equation (7.12) whether memory can reduce redundancy. "
                + "Use the finite-time aligned model. For each "
                + "alphabet size d ≥ 2 and positive integers p and q, put m = qp. "
                + "Write H for the empirical entropy of aligned p-blocks and S for the sum "
                + "of exp(−q H(b)) over individual segments b.")),
            Paragraph(Text(
                "Write Improvement(d,p,q) for the existence of a positive finite memory budget, "
                + "a nonempty finite cascade of stages whose positive memory sizes have product "
                + "at most that budget, an initial joint memory law and a margin ε > 0. "
                + "Each stage acts on the current segment and its own memory coordinate for a "
                + "fixed nonnegative time t. Its generator Q has nonnegative off-diagonal rates, "
                + "zero row sums and detailed balance with weights exp(−E). Its transition "
                + "kernel exp(tQ) preserves all other memory coordinates.")),
            Paragraph(Text(
                "All these choices precede J ≥ 1 and the deterministic tape of J segments. "
                + "Run the stages in order on each segment and carry memory to the next. "
                + "Let W be the expected sum of outgoing minus incoming energies in units of kT. "
                + "Replacing a segment pays nothing. The required bound on every tape is "
                + "log(d) − H/p − W/(mJ) ≤ log(S)/m − ε.")),
            Describe.Lean(DescribeId.Create("positive-answer"),
                DeclarationHandle.Create(Prefix + "positive_answer"),
                H("A fixed finite-time cascade beats the benchmark"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "OneBitEngine.two_states_work supplies the construction. The first "
                        + "stage retains a bit initially set to false. The remaining refresh "
                        + "stages have singleton memories. Finite-time conditional drift "
                        + "and telescoping memory penalties give a majority-class gain. "
                        + "Empirical entropy slack covers minority losses. The majority "
                        + "label enters only the proof.")),
                    Paragraph(Text(
                        "Choose budget two and n + 1 stages. OneBitEngine.memorySize_pos "
                        + "and OneBitEngine.memorySize_prod establish the size constraints. "
                        + "Each generator supplies its energies, rates and detailed-balance "
                        + "conditions. The construction supplies nonnegative times, a "
                        + "normalized initial law and the uniform positive margin."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("merhav-2026-memory-redundancy"),
                    ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var d = F.Id("d");
        var p = F.Id("p");
        var q = F.Id("q");
        var goal = new Formula.Apply(F.Id("Improvement"), [d, p, q]);
        var body = Implies(Le(D(2), d),
            Implies(Lt(D(0), p), Implies(Lt(D(0), q), goal)));
        return Disp(All("d", All("p", All("q", body))));
    }

    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            Seq(Mathbb, Grp(F.Id("N"))), body);
    private static Formula Lt(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
