using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class GudaySahinCoefficientCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Partitions/GudaySahinCoefficientCount.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/gudaysahin2026conditional");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At cutoff six and sum nine, twenty-five distinct numerical products satisfy the residue exclusions. The proposed formula gives twenty-two.",
        H("Güday–Sahin's coefficient count"), Blocks(
            Describe.Lean(DescribeId.Create("guday-sahin-coefficient-count-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture 2"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For each natural cutoff m and sum d, let T(m,d) be the set of ordered triples (x,y,z) in {0,…,m}³ with x+y+z=d. The subset W(m,d) requires x≠y, x≠z and y≠z as integers. Their cardinalities are the source's w and w-star.")),
                    Paragraph(Text("The admissible subset requires y mod 3 ≠ (x+1) mod 3 and z mod 3 ≠ (x+2) mod 3. These are the two exclusions in equation (13), with i chosen as the residue of x. P(m,d,a) is the image of this subset under the real multiplication map (x,y,z) ↦ a(0,x) a(1,y) a(2,z). Each distinct product occurs once in the image.")),
                    Paragraph(Text("The period-three recurrence uses natural m>3, real coefficient rows a indexed by 0, 1 and 2, and a(i,m) nonzero for each row. The zero-lag coefficient a(i,0) is one. Only columns 0 through m are read. The sum d ranges over the multiples of three from zero through 3m. Cardinalities on both sides are interpreted in the reals, and division by two is exact. The source's alternative form uses the cardinality of T(m,d) outside W(m,d)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("guday-sahin-coefficient-count-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Twenty-five products at cutoff six"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take m=6 and d=9, with real coefficient rows obtained by casting the natural powers of 2, 3 and 5. The three zero powers are one and the three sixth powers are nonzero.")),
                    Paragraph(Text("Finite enumeration gives 37 ordered triples of sum nine, 30 with pairwise distinct integer parts, and 25 distinct natural products from the admissible triples. Casting each natural product to the reals preserves products and is injective, so the numerical real image also has cardinality 25. The right-hand side is 37−30/2=22.")),
                    Paragraph(Text("All six permutations of (0,3,6) have distinct integer parts and all three residues equal. They pass both exclusions. Counting just half of those six loses three admissible products. Example 4 displays the same 25 index triples in the formal coefficient of E³ before its padded columns 5 and 6 are set to zero."))),
                DescribeRole.Theorem))));

    private static Formula ClaimFormula()
    {
        var m = F.Id("m");
        var d = F.Id("d");
        var a = F.Id("a");
        var hypotheses = Call("AdmissibleRows", a, m);
        var fromThree = new Formula.Relation(D(3), FormulaRelationOperator.LessThan, m);
        var withinBound = new Formula.Relation(d, FormulaRelationOperator.LessThanOrEqual, Multiply(D(3), m));
        var multipleOfThree = Call("Divides", D(3), d);
        var equality = Eq(Card(Call("P", m, d, a)),
            Subtract(Card(Call("T", m, d)), new Formula.Fraction(Card(Call("W", m, d)), D(2))));
        return All("m", Nat(), new Formula.TypeArrow(fromThree,
            All("a", Call("RealRows", D(3)), new Formula.TypeArrow(hypotheses,
            All("d", Nat(), new Formula.TypeArrow(withinBound,
            new Formula.TypeArrow(multipleOfThree, equality)))))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Card(Formula set) => new Formula.Absolute(set);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
