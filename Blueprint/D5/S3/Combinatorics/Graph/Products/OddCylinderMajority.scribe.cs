using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Products;

internal sealed class OddCylinderMajorityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An odd-height cylinder has one more majority class than the number of paired-row blocks.",
        H("Majority C-colouring of odd-height cylinders"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-cylinder-majority-number"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Products/OddCylinderMajority.oddCylinderNumber_eq"),
                H("The exact majority C-chromatic number"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/AdjacencyProduct/lu2026majorityc"),
                    LibraryNoteRef.Create(
                        "D5/L/AdjacencyProduct/bujtasdettlafffurmanczyklaskowska2026majorityc")),
                Blocks(
                    Paragraph(Text("Take the Cartesian product of the cycle on m vertices and the path on "
                        + "2t+1 vertices, with m at least four and t at least one. The majority C-chromatic "
                        + "number is the largest number of colours in a surjective colouring in which each "
                        + "vertex has at least half of its neighbours in its own colour. The ambient degrees "
                        + "are three and four, so the majority condition is equivalent to internal degree at "
                        + "least two at every vertex. Colours may have disconnected classes.")),
                    Paragraph(Text("A class uses a budget in each row equal to half of its size in that row, "
                        + "rounded down. The total in a row is at most half the cycle length, rounded down. "
                        + "If the lowest occupied row of a class is full, it supplies at least two budget units. "
                        + "Otherwise there are vertices at the two orientations of the boundary of that row "
                        + "slice. They are distinct because a lowest-row vertex with both horizontal "
                        + "neighbours missing would have at most one same-colour neighbour. Each forces "
                        + "a vertex directly above it. The two consecutive rows then supply at least one "
                        + "unit each.")),
                    Paragraph(Text("If any class contains a full row, that class uses at least half the cycle "
                        + "length rounded down, and all other classes use at least two units each. If all "
                        + "classes lack a full row, every class uses a unit in one of the t odd-indexed rows. "
                        + "Both cases give the claimed upper bound.")),
                    Paragraph(Text("The attaining colouring gives the final row one colour, pairs the other "
                        + "rows consecutively starting with rows zero and one, and uses a separate colour "
                        + "for each product of a row pair and a two-column interval. At odd width the last "
                        + "interval contains three columns. Each block vertex has a horizontal and a "
                        + "vertical neighbour in its class, and the final row has the two cycle neighbours.")),
                    Paragraph(Text("For the cylinder formed by the nineteen-cycle and the eleven-vertex path, "
                        + "the five row pairs each supply nine classes and the final row supplies one. "
                        + "This resolves the case singled out in Lu's Section 7 with value 46."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var m = F.Id("m");
        var t = F.Id("t");
        var nat = new Formula.NamedConstant(FormulaIdentifier.Create("Nat"));
        var number = new Formula.FunctionCall(FormulaIdentifier.Create("oddCylinderNumber"), [m, t]);
        var halfWidth = new Formula.Floor(new Formula.Fraction(m, D(2)));
        var blocks = new Formula.Binary(t, FormulaBinaryOperator.Multiply, halfWidth);
        var value = new Formula.Binary(D(1), FormulaBinaryOperator.Add, blocks);
        var equality = new Formula.Relation(number, FormulaRelationOperator.Equal, value);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("m"), nat,
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("t"), nat,
                Implies(AtMost(D(4), m), Implies(AtMost(D(1), t), equality))));
    }

    private static Formula AtMost(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);

    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
