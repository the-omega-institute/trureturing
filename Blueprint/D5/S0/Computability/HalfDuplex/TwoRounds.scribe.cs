using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.HalfDuplex;

internal sealed class TwoRoundsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which functions allow both players to listen in the first of two rounds?",
        H("The cost of initial silence"),
        Blocks(
            Paragraph(Text(
                "Alice has x and Bob has y. Both must output f(x,y) from their own events "
                + "after exactly two rounds. A sender records its own bit, including on "
                + "collision. Two listeners receive arbitrary, independently chosen bits. "
                + "SilentRuns requires one protocol that is correct for every input and "
                + "adversary and has some input pair on which both players listen first.")),
            Paragraph(Text(
                "Rows means each row is constant. Rows applied to the transpose says "
                + "each column is constant. SmallRange requires one attained output "
                + "and two further values, possibly repeated, that together cover all "
                + "outputs. The attained value rules out empty input products, which "
                + "supply no witness for silence.")),
            Paragraph(Text(
                "The operational definitions are those of Lean4Human 9F5D. The local "
                + "event notation adapts TwoRoundViews by chronoai-shining. The "
                + "classification extends the two-round analysis used for Kuptsov’s "
                + "depth-three question.")),
            Describe.Lean(
                DescribeId.Create("silent-runs-iff"),
                DeclarationHandle.Create("D5/S0/Computability/HalfDuplex/TwoRounds.silent_runs_iff"),
                H("Silence permits three values of one coordinate"),
                StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Suppose an initial listener on Bob’s side can listen again. "
                        + "On an initially listening row, the adversary can reproduce "
                        + "both of Alice’s observations against that column. Hence every "
                        + "such row is constant. In a row starting with a send, a second "
                        + "send or a constant decoder also fixes the output. Otherwise "
                        + "Bob must send second. His first view can be reproduced against "
                        + "an initially listening row, forcing equality with that row. "
                        + "If Bob always sends after "
                        + "either first received bit, replay against a listening Alice input "
                        + "makes each initially listening column constant. The extension "
                        + "argument with roles exchanged covers all columns.")),
                    Paragraph(Text(
                        "Transpose if needed so rows are constant. Fix a listening Bob "
                        + "input and tabulate his decoder by two bits. When Bob sends in "
                        + "round two he ignores the second bit. Fix Alice’s initially "
                        + "listening input and her first received bit. Both choices of Bob’s "
                        + "first bit then allow the same second parameter and give the same "
                        + "output. Two entries coincide, leaving at most three values. "
                        + "Row constancy extends this bound to the whole input product.")),
                    Paragraph(Text(
                        "Conversely, for the attained default value Alice listens and "
                        + "then sends zero. For the two other values she sends their "
                        + "distinguishing bit and then one. Test the default first to "
                        + "allow repeated values. Bob always listens. The "
                        + "last bit tells him when to ignore his first bit. Alice’s own "
                        + "history identifies the answer. Transposition covers the "
                        + "other orientation."))),
                DescribeRole.Theorem))));

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Apply(string name, Formula arg) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [arg]);

    private static Formula Statement()
    {
        Formula type = Seq(Operatorname, Grp(F.Id("Type")));
        Formula function = new Formula.TypeArrow(F.Id("X"), new Formula.TypeArrow(F.Id("Y"), F.Id("Z")));
        Formula f = F.Id("f");
        Formula either = new Formula.Logic(Apply("Rows", f), FormulaLogicOperator.Or,
            Apply("Rows", Apply("transpose", f)));
        Formula law = new Formula.Logic(Apply("SilentRuns", f), FormulaLogicOperator.Iff,
            new Formula.Logic(either, FormulaLogicOperator.And, Apply("SmallRange", f)));
        return All("X", type, All("Y", type, All("Z", type, All("f", function, law))));
    }
}
