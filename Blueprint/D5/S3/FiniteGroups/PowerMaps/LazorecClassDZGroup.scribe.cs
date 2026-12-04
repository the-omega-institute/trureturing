using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.PowerMaps;

internal sealed class LazorecClassDZGroupDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/PowerMaps/LazorecClassDZGroup";
    private static readonly LibraryNoteRef Lazorec =
        LibraryNoteRef.Create("D5/L/Algebra/lazorec2026setequations");
    private static readonly LibraryNoteRef ZGroups =
        LibraryNoteRef.Create("D5/L/Algebra/mathlib2026zgroupstructure");

    public DocumentDefinition Create()
    {
        var g = F.Id("G");
        var l = F.Id("L");
        var n = F.Id("n");
        var p = F.Id("p");
        var sylow = F.Id("P");
        var q = F.Id("q");
        var x = F.Id("x");
        var r = Seq(F.Id("N"), Underscore, Grp(n, Comma, l));
        var nonempty = Seq(Mathcal, Grp(F.Id("P")), Caret, Grp(Star), Open, g, Close);
        var classD = Seq(Mathcal, Grp(F.Id("D")));
        var m = Seq(OpenBracket, g, Colon, sylow, CloseBracket);
        var quotient = Seq(g, Slash, sylow);
        var c = Seq(F.Id("C"), Underscore, Grp(g), Open, sylow, Close);
        var roots = Count(Set("x", g, And(Rel(Call("quot", x), FormulaRelationOperator.Equal, q),
            Rel(new Formula.Power(x, m), FormulaRelationOperator.Equal, D(1)))));
        var meets = Bind(FormulaQuantifier.Exists, "x", g, And(
            Rel(x, FormulaRelationOperator.MemberOf, c),
            Rel(Call("quot", x), FormulaRelationOperator.Equal, q)));
        var definition = IffOf(Rel(g, FormulaRelationOperator.MemberOf, classD),
            All("n", Seq(Mathbb, Grp(F.Id("N"))),
                All("L", Call("Set", g), Imp(And(Rel(n, FormulaRelationOperator.GreaterThan, D(0)),
                    And(Rel(l, FormulaRelationOperator.NotEqual, Varnothing),
                        Rel(Count(r), FormulaRelationOperator.GreaterThan, D(0)))),
                    Rel(Count(r), FormulaRelationOperator.Divides,
                        new Formula.Power(Count(nonempty), Count(l)))))));
        var cosets = All("p", Seq(Mathbb, Grp(F.Id("N"))), Instance(Call("Prime", p),
            All("P", Seq(F.Id("Sylow"), Underscore, Grp(p), Open, g, Close),
                Instance(Call("Normal", sylow), Instance(Call("IsCyclic", sylow),
                    All("q", quotient, And(
                        Imp(meets, Rel(roots, FormulaRelationOperator.Equal, D(1))),
                        Imp(Seq(Neg, Open, meets, Close),
                            Rel(roots, FormulaRelationOperator.Equal, Count(sylow))))))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Lazorec's set-image divisibility in finite groups with cyclic Sylow subgroups.",
            H("Cyclic Sylow subgroups and power fibers"),
            Blocks(
                Describe.Lean(DescribeId.Create("lazorec-class-d"), DeclarationHandle.Create(Module + ".classD"),
                    H("Lazorec's class D"), StatementSource.FromAuthor(Disp(Scope(definition))),
                    AssessedProvenance.FromLiterature(Lazorec),
                    Blocks(Paragraph(Text("For a positive exponent n and a nonempty target L, N(n,L) counts "
                        + "the subsets whose pointwise n-th power image equals L. Attainability means "
                        + "that this count is positive. The right-hand side uses the number of "
                        + "nonempty subsets of G raised to the cardinality of L. An image equal to a "
                        + "nonempty L automatically comes from a nonempty subset."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("lazorec-coset-root-count"),
                    DeclarationHandle.Create(Module + ".root_coset_card"),
                    H("Index-th roots in a quotient coset"), StatementSource.FromAuthor(Disp(Scope(cosets))),
                    AssessedProvenance.FromRepo(ZGroups),
                    Blocks(Paragraph(Text("The quotient map is quot, and C_G(P) is the centralizer of P. "
                        + "Schur–Zassenhaus gives a root representative in each coset. A centralizing "
                        + "representative commutes with its translates by P, and the index power map "
                        + "permutes P. A noncentralizing representative acts by a unit u on the cyclic "
                        + "p-group P. Its action has order prime to p, so u minus one is a unit. "
                        + "Conjugation by P then reaches every lift in that coset."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("lazorec-zgroup-classification"),
                    DeclarationHandle.Create(Module + ".classD_iff_cyclic_of_zgroup"),
                    H("Classification when all Sylow subgroups are cyclic"),
                    StatementSource.FromAuthor(Disp(Scope(Instance(Call("IsZGroup", g),
                        IffOf(Rel(g, FormulaRelationOperator.MemberOf, classD), Call("IsCyclic", g)))))),
                    AssessedProvenance.FromRepo(Lazorec, ZGroups),
                    Blocks(Paragraph(Text("A noncentral normal cyclic Sylow subgroup P gives a failed "
                        + "attainable target consisting of the identity at the positive exponent [G:P]. "
                        + "Put t = [C_G(P):P] and d = [G:C_G(P)]. Summing over quotient cosets gives "
                        + "t times the factor 1 + (d − 1)|P|. This factor "
                        + "is coprime to |P| and exceeds d if P is noncentral. Thus the "
                        + "root count fails to divide |G|. Mersenne divisibility transfers this failure "
                        + "to the singleton set-image count.")),
                        Paragraph(Text("The commutator subgroup is cyclic and Hall, and its quotient "
                        + "is cyclic. Its Sylow factors are normal in G. If G belongs to D, they are "
                        + "central by the singleton test, so G is abelian and equals its cyclic "
                        + "abelianization. In a cyclic group each nonempty power fiber is a kernel "
                        + "coset. Every attainable set-image count is the product, over its target "
                        + "elements, of the counts of nonempty subsets of their fibers."))),
                    DescribeRole.Theorem))));
    }

    private static Formula Scope(Formula body) => All("G", Seq(F.Id("Type"), Star),
        Instance(Call("Group", F.Id("G")), Instance(Call("Finite", F.Id("G")), body)));
    private static Formula Set(string name, Formula type, Formula condition) =>
        Seq(OpenBrace, Sp, F.Id(name), Colon, Sp, type, Sp, Mid, Sp, condition, Sp, CloseBrace);
    private static Formula Count(Formula body) => Seq(Lvert, Sp, body, Sp, Rvert);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Bind(FormulaQuantifier binder, string name, Formula type, Formula body) =>
        new Formula.Bind(binder, FormulaIdentifier.Create(name), type, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
    private static Formula Rel(Formula left, FormulaRelationOperator rel, Formula right) =>
        new Formula.Relation(left, rel, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula IffOf(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
}
