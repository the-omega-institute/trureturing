using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class BareChairDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/BareChair.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact subdivision and periodic lattice tiling of the bare three-dimensional chair.",
        H("The Bare Three-Dimensional Chair"),
        Blocks(
            Paragraph(Text("Integer triples are the lower corners of unit cells. "
                + "Write P for the right-associated product of three copies of the integers.")),
            new DocumentBlock.DisplayFormula(Disp(EqTo(Points, Product(Integers, Product(Integers, Integers))))),
            Node("cell", "A box with one corner removed", CellFormula(),
                "At positive scale s, keep the cells of the side-2s box except those in the "
                + "upper corner cube of side s. At nonpositive scale the set is empty.",
                DescribeRole.Definition),
            Node("place", "The eight child placements", PlaceFormula(),
                "Index 7 translates a chair by s in every coordinate. "
                + "The three binary digits of each other index select which axes to reflect. "
                + "The x, y and z axes use the bits of weights 1, 2 and 4, respectively. "
                + "Each reflection sends the local cell anchor u to 4s minus 1 minus u. "
                + "The reflected upper half in that axis starts at 2s.",
                DescribeRole.Definition),
            Node("child_contained", "Every placed child cell lies in the parent", ContainmentFormula(),
                "The central translation and the seven outer placements take each legal local cell "
                + "into the doubled chair. This implication applies to every placement, "
                + "including when testing a point outside the parent.", DescribeRole.Theorem),
            Node("subdivision", "Exact subdivision with unique ownership", SubdivisionFormula(),
                "For a cell in the doubled chair, test whether all three coordinates lie in "
                + "the half-open interval from s to 3s. Inside this cube subtract s in each axis. "
                + "Outside, the half of each axis determines the child index and hence the reflections. "
                + "A reflected child omits exactly the cells in its half-box that would overlap the center. "
                + "The outer all-upper half-box is absent from the parent. "
                + "These tests recover both the child and its original cell from every valid placement.",
                DescribeRole.Theorem),
            Node("weight", "The integer weight", WeightFormula(),
                "The coefficients 1, 2 and 4 read unit-chair coordinates as binary digits.",
                DescribeRole.Definition),
            Node("shifts", "The translation subgroup", ShiftsFormula(),
                "The linear weight has coefficients 1, 2 and 4. The shifts form the additive subgroup "
                + "of triples with weight divisible by seven.", DescribeRole.Definition),
            Node("lattice_tiling", "Unique decomposition of every lattice point", TilingFormula(),
                "The bare unit chair has one representative for each residue modulo seven. "
                + "Read the least nonnegative residue of the point's weight in binary to select the "
                + "representative. Subtract that cell to recover the translation. On the unit chair "
                + "the weight lies between zero and six and determines all three coordinates.",
                DescribeRole.Theorem),
            Node("periods", "Periods of the unique tiling decomposition", PeriodFormula(),
                "If a point is covered by a shift and a local cell, adding a subgroup vector to "
                + "the shift gives a decomposition of the translated point with the same local cell. "
                + "Uniqueness in the lattice tiling forces every decomposition of that point to be "
                + "this pair. Conversely, take a decomposition of the origin. If the vector preserves "
                + "the local cell and translates its shift, subtracting the original shift from the "
                + "new shift shows that the vector belongs to the subgroup. The same vectors preserve "
                + "the translation set. The axial vector (7,0,0) has weight seven and is nonzero.",
                DescribeRole.Theorem))));

    private static DocumentBlock.Describe Node(string name, string title, Formula formula,
        string commentary, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("bare-chair-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(commentary))), role);

    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula Points => F.Id("P");
    private static Formula Indices => Call("Fin", D(8));
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Triple(Formula x, Formula y, Formula z) =>
        Paren(Seq(x, Comma, Sp, y, Comma, Sp, z));
    private static Formula Pair(Formula x, Formula y) => Paren(Seq(x, Comma, Sp, y));
    private static Formula Part(Formula value, int index) => Seq(value, Dot, D((byte)index));
    private static Formula Product(Formula left, Formula right) => Seq(left, Sp, Times, Sp, right);
    private static Formula Add(Formula left, Formula right) => Seq(left, Sp, Plus, Sp, right);
    private static Formula Sub(Formula left, Formula right) => Seq(left, Sp, Minus, Sp, right);
    private static Formula EqTo(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Mem(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.MemberOf, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.And, Paren(right));
    private static Formula IffTo(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.Iff, Paren(right));
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Paren(left), FormulaLogicOperator.Implies, Paren(right));
    private static Formula Not(Formula value) => Seq(Neg, Paren(value));
    private static Formula Bind(Formula variable, Formula type) =>
        Paren(Seq(variable, Sp, Colon, Sp, type));
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Bind(variable, type), Comma, Sp, body);
    private static Formula Unique(Formula variable, Formula type, Formula body) =>
        Call("ExistsUnique", Paren(Seq(Bind(variable, type), Sp, Mapsto, Sp, body)));
    private static Formula If(Formula condition, Formula yes, Formula no) =>
        Seq(Call("if", Paren(condition)), Sp, Call("then", yes), Sp, Call("else", no));
    private static Formula Cell(Formula scale, Formula p) => Call("cell", scale, p);
    private static Formula Place(Formula scale, Formula i, Formula p) => Call("place", scale, i, p);
    private static Formula InShifts(Formula p) => Mem(p, F.Id("shifts"));

    private static Formula CellFormula()
    {
        Formula s = F.Id("s"), p = F.Id("p");
        Formula x = Part(p, 1), y = Part(Part(p, 2), 1), z = Part(Part(p, 2), 2);
        Formula width = Product(D(2), s);
        Formula Range(Formula a) => And(Le(D(0), a), Lt(a, width));
        Formula upper = And(Le(s, x), And(Le(s, y), Le(s, z)));
        return All(s, Integers, All(p, Points, IffTo(Cell(s, p),
            And(Range(x), And(Range(y), And(Range(z), Not(upper)))))));
    }

    private static Formula PlaceFormula()
    {
        Formula s = F.Id("s"), i = F.Id("i"), u = F.Id("u");
        Formula x = Part(u, 1), y = Part(Part(u, 2), 1), z = Part(Part(u, 2), 2);
        Formula value = Call("val", i);
        Formula Axis(Formula bit, Formula a) => If(EqTo(bit, D(0)),
            a, Paren(Sub(Sub(Product(D(4), s), D(1)), a)));
        Formula bx = Call("mod", value, D(2));
        Formula by = Call("mod", Call("div", value, D(2)), D(2));
        Formula bz = Call("div", value, D(4));
        return All(s, Integers, All(i, Indices, All(u, Points,
            EqTo(Place(s, i, u), If(EqTo(value, D(7)),
                Triple(Add(s, x), Add(s, y), Add(s, z)), Triple(Axis(bx, x), Axis(by, y), Axis(bz, z)))))));
    }

    private static Formula ContainmentFormula()
    {
        Formula s = F.Id("s"), a = F.Id("a");
        Formula local = Part(a, 2);
        return All(s, Integers, All(a, Product(Indices, Points), Implies(Cell(s, local),
            Cell(Paren(Product(D(2), s)), Place(s, Part(a, 1), local)))));
    }

    private static Formula SubdivisionFormula()
    {
        Formula s = F.Id("s"), p = F.Id("p"), a = F.Id("a");
        Formula local = Part(a, 2);
        return All(s, Integers, All(p, Points, IffTo(Cell(Paren(Product(D(2), s)), p),
            Unique(a, Product(Indices, Points), And(Cell(s, local),
                EqTo(Place(s, Part(a, 1), local), p))))));
    }

    private static Formula WeightFormula()
    {
        Formula p = F.Id("p");
        Formula x = Part(p, 1), y = Part(Part(p, 2), 1), z = Part(Part(p, 2), 2);
        Formula weight = Add(Add(x, Product(D(2), y)), Product(D(4), z));
        return All(p, Points, EqTo(Call("weight", p), weight));
    }

    private static Formula ShiftsFormula()
    {
        Formula p = F.Id("p");
        return All(p, Points, IffTo(InShifts(p), EqTo(Call("mod", Call("weight", p), D(7)), D(0))));
    }

    private static Formula Covers(Formula p, Formula a)
    {
        Formula shift = Part(a, 1), cell = Part(a, 2);
        return And(InShifts(shift), And(Cell(D(1), cell), EqTo(Add(shift, cell), p)));
    }

    private static Formula TilingFormula()
    {
        Formula p = F.Id("p"), a = F.Id("a");
        return All(p, Points, Unique(a, Product(Points, Points), Covers(p, a)));
    }

    private static Formula TilingInvariance(Formula v)
    {
        Formula p = F.Id("p"), a = F.Id("a"), b = F.Id("b");
        Formula placements = Product(Points, Points);
        Formula translated = Pair(Add(Part(a, 1), v), Part(a, 2));
        return All(p, Points, All(a, placements, Implies(Covers(p, a),
            All(b, placements, IffTo(Covers(Add(p, v), b), EqTo(b, translated))))));
    }

    private static Formula ShiftInvariance(Formula v)
    {
        Formula t = F.Id("t");
        return All(t, Points, IffTo(InShifts(Paren(Add(t, v))), InShifts(t)));
    }

    private static Formula PeriodFormula()
    {
        Formula v = F.Id("v");
        Formula axial = Triple(D(7), D(0), D(0));
        return And(All(v, Points, IffTo(TilingInvariance(v), InShifts(v))),
            And(All(v, Points, IffTo(ShiftInvariance(v), InShifts(v))),
                And(Not(EqTo(axial, D(0))),
                    And(TilingInvariance(axial), ShiftInvariance(axial)))));
    }
}
