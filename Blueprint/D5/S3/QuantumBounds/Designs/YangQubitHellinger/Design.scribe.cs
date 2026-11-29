using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs.YangQubitHellinger;

internal sealed class DesignDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/YangQubitHellinger/Design.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/yang2026sharp");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extract the fourth tensor equation and the single-copy POVM from exact qubit designs.",
        H("Positively weighted exact complex projective qubit designs"),
        Blocks(Describe.Lean(
            DescribeId.Create("exact-weighted-qubit-design"),
            DeclarationHandle.Create(Owner + "ExactQubitDesign"),
            H("Exactness at every order up to the design strength"),
            StatementSource.FromAuthor(Disp(DesignFormula())),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(
                "Section II.2 and Eq. (2) require a finite family of strictly positive design "
                + "weights of sum one and unit complex kets. The moment is required for every "
                + "positive order through t. The normalized symmetric projector has denominator "
                + "n plus one at order n in dimension two. The first moment normalizes the "
                + "single-copy effects. The fourth moment, when available, is transported to "
                + "the basis of four qubit factors."))),
            DescribeRole.Definition))));

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, F.Id(name), Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula ImpliesFormula(Formula premise, Formula result) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, result);

    private static Formula Both(Formula left, Formula right) =>
        new Formula.Logic(Seq(Open, left, Close), FormulaLogicOperator.And, Seq(Open, right, Close));

    private static Formula SumOutcomes(Formula body) =>
        Seq(Sum, Underscore, Grp(F.Id("i"), Colon, Sp, Iota), Sp, body);

    private static Formula DesignFormula()
    {
        var t = F.Id("t");
        var n = F.Id("n");
        var i = F.Id("i");
        var w = F.Id("w");
        var psi = F.Id("psi");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var vector = new Formula.TypeArrow(Call("Fin", D(2)), complex);
        var wi = Call("w", i);
        var psiI = Call("psi", i);
        var positive = All("i", Iota, new Formula.Relation(D(0), FormulaRelationOperator.LessThan, wi));
        var total = Equal(SumOutcomes(wi), D(1));
        var unit = All("i", Iota, Equal(Call("dotProduct", Call("star", psiI), psiI), D(1)));
        var equation = Equal(
            SumOutcomes(Call("smul", Seq(Open, wi, Colon, Sp, complex, Close),
                Call("tensorPower", n, Call("density", psiI)))),
            Call("smul", new Formula.Fraction(D(1), Add(n, D(1))), Call("symmetricProjector", n)));
        var moment = All("n", nat, ImpliesFormula(AtMost(D(1), n),
            ImpliesFormula(AtMost(n, t), equation)));
        var body = new Formula.Logic(Call("ExactQubitDesign", t, w, psi), FormulaLogicOperator.Iff,
            Both(positive, Both(total, Both(unit, moment))));
        return Seq(Forall, Sp, Open, Iota, Colon, Sp, F.Id("Type"), Close, Sp,
            OpenBracket, Call("Fintype", Iota), CloseBracket, Comma, Sp,
            All("t", nat, All("w", new Formula.TypeArrow(Iota, real),
                All("psi", new Formula.TypeArrow(Iota, vector), body))));
    }
}
