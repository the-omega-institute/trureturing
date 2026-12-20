using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability;

internal sealed class LogicalLutWiringDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bit selection commutes with evaluation of a NAND gate list.",
        H("Six-Input Logical LUT Wiring"),
        Blocks(Describe.Lean(DescribeId.Create("evaluation-at-address"),
            DeclarationHandle.Create("D5/S0/Computability/LogicalLutWiring.evaluation_at_address"),
            H("Evaluating NAND gates and reading one address commute"),
            StatementSource.FromAuthor(Disp(EvaluationFormula())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The formula uses readAt(m) for the function that shifts a word right "
                + "by m and reads bit zero. The operation wordNAND(a, b) complements the bitwise "
                + "AND of the two words, and boolNAND(a, b) negates Boolean conjunction. A Gate "
                + "is an ordered pair of natural-number wire indices.")),
                Paragraph(Text("At any address m, read the selected bit of each initial word. "
                + "Evaluate the same list of gates on those Boolean values. The resulting wire list "
                + "agrees with selecting that bit from each wire of the word evaluation. Out-of-range "
                + "wire references use zero for words and false for Boolean values."))),
            DescribeRole.Theorem))));

    private static Formula EvaluationFormula()
    {
        Formula m = F.Id("m"), w = F.Id("w"), g = F.Id("g");
        Formula read = Call("readAt", m);
        Formula wordEval = Call("evaluateWith", F.Id("wordNAND"), Num(0), w, g);
        Formula bitEval = Call("evaluateWith", F.Id("boolNAND"), F.Id("false"), Call("map", read, w), g);
        return All("m", Call("Fin", Num(64)), All("w", Call("List", Call("BitVec", Num(64))),
            All("g", Call("List", F.Id("Gate")), Equal(Call("map", read, wordEval), bitEval))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
