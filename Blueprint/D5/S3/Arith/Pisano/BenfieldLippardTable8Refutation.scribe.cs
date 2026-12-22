using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Pisano;

internal sealed class BenfieldLippardTable8RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Pisano/BenfieldLippardTable8Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/benfieldlippard2025pisanozeros");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unrestricted reading of the (1, 2) cell of Table 8 predicts two zeros modulo six, but the exact period has one.",
        H("A counterexample to the unrestricted (1, 2) Table 8 reading"),
        Blocks(
            Node("table-cell", "The unrestricted Table 8 reading", "claim",
                ClaimFormula(),
                "The recurrence starts at zero and one and satisfies Fₙ₊₂ = aFₙ₊₁ − Fₙ. "
                    + "For a modulus d, P(a,d,p) says that p is the least positive period "
                    + "from index zero, and Z(a,d,p) counts zero residues at indices from zero "
                    + "through p − 1. The (1, 2) cell predicts two zeros at the least common "
                    + "multiple for nondegenerate a and all moduli greater than one.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("table-cell-refuted", "The unrestricted reading is false", "result",
                Disp(new Formula.Not(F.Id("claim"))),
                "At a = 4 the periods modulo two, three and six are 2, 6 and 6. "
                    + "Each length is the first positive return of the initial residue pair. "
                    + "The blocks are (0, 1), (0, 1, 1, 0, 2, 2), and "
                    + "(0, 1, 4, 3, 2, 5), giving zero counts 1, 2 and 1. "
                    + "This refutes the cell on the unrestricted reading. Theorem 4.27 "
                    + "requires both moduli to be odd when the coefficient is even.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("benfield-lippard-table8-1-2-refutation"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula ClaimFormula()
    {
        var a = F.Id("a");
        var m = F.Id("m");
        var n = F.Id("n");
        var p = F.Id("p");
        var q = F.Id("q");
        var r = F.Id("r");
        var lcm = Call("lcm", m, n);
        var conditions = Less(D(2), new Formula.Absolute(a));
        conditions = And(conditions, Less(D(1), m));
        conditions = And(conditions, Less(D(1), n));
        conditions = And(conditions, Call("P", a, m, p));
        conditions = And(conditions, Call("P", a, n, q));
        conditions = And(conditions, Call("P", a, lcm, r));
        conditions = And(conditions, Equal(Call("Z", a, m, p), D(1)));
        conditions = And(conditions, Equal(Call("Z", a, n, q), D(2)));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var body = new Formula.BindMany(FormulaQuantifier.ForAll,
            [new(FormulaIdentifier.Create("a"), new Formula.Integers()),
                Natural("m", naturals), Natural("n", naturals), Natural("p", naturals),
                Natural("q", naturals), Natural("r", naturals)],
            new Formula.Logic(Par(conditions), FormulaLogicOperator.Implies,
                Equal(Call("Z", a, lcm, r), D(2))));
        return Disp(new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, Par(body)));
    }

    private static Formula.BoundVariable Natural(string name, Formula naturals) =>
        new(FormulaIdentifier.Create(name), naturals);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Par(Formula formula) => Seq(Open, formula, Close);

    private static DocumentBlock Node(string id, string title, string declaration,
        Formula formula, string prose, DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);
}
