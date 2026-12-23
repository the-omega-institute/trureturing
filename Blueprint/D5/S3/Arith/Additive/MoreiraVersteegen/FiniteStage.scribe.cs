using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive.MoreiraVersteegen;

internal sealed class MoreiraVersteegenFiniteStageDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite family of translates can be hit with prescribed positive cell quotas.",
        H("Simultaneous finite translate hitting"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cell"),
                DeclarationHandle.Create(Prefix + "cell"),
                H("Aligned cells"),
                StatementSource.FromAuthor(Disp(CellFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Cell j contains the integers from jL through (j+1)L−1. Its cardinality is L."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("finite-cell-translates-hit"),
                DeclarationHandle.Create(Prefix + "finite_cell_translates_hit"),
                H("Exact quotas and hits for every contained translate"),
                StatementSource.FromAuthor(Disp(HittingFormula())),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/GraphInvariants/atlas2026finitelovasz")),
                Blocks(
                    Paragraph(Text("Let cellUnion(L,J) be the union of the cells indexed by the arbitrary finite set J, "
                        + "and T(B,c) the image of B under b ↦ b+c for a nonnegative shift c. "
                        + "The numerical criterion is a real inequality. "
                        + "Choose one point independently and uniformly in each cell of J. "
                        + "For every translate contained in the union, its miss event consists of all tuples avoiding that translate. "
                        + "There are finitely many candidate shifts because the image of one fixed member of B must lie in the finite union.")),
                    Paragraph(Text("If a translate has s_j points in cell j, its miss probability is the product of 1−s_j/L. "
                        + "Bernoulli's inequality bounds each factor by (1−1/L) raised to s_j, and the exponents sum to k. "
                        + "Join distinct shifts whose translates share a cell. Each cell meets at most Lk shifts because a hit at y in the cell "
                        + "from b in B determines c = y−b. A translate meets at most k cells, giving maximum degree at most Lk².")),
                    Paragraph(Text("A conjunction of nonneighbor miss events imposes no constraint on the cells used by the given event. "
                        + "Product cardinality gives joint independence from each such conjunction. "
                        + "The finite symmetric Lovász local lemma gives a tuple hitting every contained translate. "
                        + "Enlarge its chosen point in each cell to exactly r(j) points. The cells are disjoint, "
                        + "and every initial hit survives enlargement. With no candidate shifts, any choice of tuple suffices."))),
                DescribeRole.Theorem))));

    private static Formula CellFormula()
    {
        var length = F.Id("L");
        var index = F.Id("j");
        return All("L", Nat(), All("j", Nat(), Eq(Call("cell", length, index),
            Call("Ico", Mul(index, length), Mul(Par(Add(index, D(1))), length)))));
    }

    private static Formula HittingFormula()
    {
        var length = F.Id("L");
        var size = F.Id("k");
        var indices = F.Id("J");
        var pattern = F.Id("B");
        var index = F.Id("j");
        var deleted = F.Id("D");
        var shift = F.Id("c");
        var quota = Call("r", index);
        var cell = Call("cell", length, index);
        var stage = Call("cellUnion", length, indices);
        var translate = Call("T", pattern, shift);
        var finset = Call("Finset", Nat());
        var quotaBounds = All("j", Nat(), Imp(Member(index, indices), And(Le(D(1), quota), Le(quota, length))));
        var exactQuota = All("j", Nat(), Imp(Member(index, indices), Eq(Card(Inter(deleted, cell)), quota)));
        var translateHit = All("c", Nat(), Imp(Subset(translate, stage), Call("Nonempty", Inter(deleted, translate))));
        var witness = Some("D", finset, And(Subset(deleted, stage), Par(exactQuota), Par(translateHit)));

        var missBound = new Formula.Power(Par(Sub(D(1), new Formula.Fraction(D(1), length))), size);
        var degreePlusOne = Par(Add(Mul(length, new Formula.Power(size, D(2))), D(1)));
        var criterion = Le(Mul(Mul(Call("exp", D(1)), missBound), degreePlusOne), D(1));
        var quotas = All("r", new Formula.TypeArrow(Nat(), Nat()), Imp(Par(quotaBounds), Par(witness)));
        var inputs = All("J", finset, All("B", finset, Imp(Eq(Card(pattern), size), Par(quotas))));
        return All("L", Nat(), All("k", Nat(), Imp(Par(And(Le(D(2), length), Lt(D(0), size), criterion)),
            Par(inputs))));
    }

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Par(Formula formula) => Seq(Open, formula, Close);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Card(Formula set) => Call("card", set);
    private static Formula Inter(Formula a, Formula b) => Call("inter", a, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Lt(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula Subset(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.SubsetOf, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(params Formula[] terms)
    {
        var result = terms[^1];
        for (var index = terms.Length - 2; index >= 0; --index)
            result = new Formula.Logic(terms[index], FormulaLogicOperator.And, result);
        return result;
    }
}
