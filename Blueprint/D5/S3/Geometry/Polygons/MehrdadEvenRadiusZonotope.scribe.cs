using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons;

internal sealed class MehrdadEvenRadiusZonotopeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/mehrdad2026minimum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every dimension at least seven and every positive even radius has a lattice point without bounded integer generator coefficients.",
        H("Integral representation fails at every positive even radius in dimension at least seven"),
        Blocks(Describe.Lean(
            DescribeId.Create("mehrdad-even-radius-zonotope-counterexample"),
            DeclarationHandle.Create("D5/S3/Geometry/Polygons/MehrdadEvenRadiusZonotope.counterexample"),
            H("A lattice point with only a bounded real representation"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "Take each nonzero primitive direction of sup norm at most n whose first nonzero "
                    + "coordinate is positive. Both representations require equality at every coordinate. "
                    + "Each coefficient is between zero and the floor of n divided by the direction’s "
                    + "sup norm. RealRep allows real coefficients and IntegerRep requires integer coefficients.")),
                Paragraph(Text(
                    "A supporting functional encodes four linear relations in the first seven "
                    + "coordinates and forces all additional coordinates to vanish on its zero set. "
                    + "On the corresponding maximizing face, the first coordinate of every direction "
                    + "is divisible by n. Half the sum of three primitive face directions has integral "
                    + "coordinates and first coordinate 3n/2. Translating this midpoint by the integral "
                    + "maximizing corner gives the desired point. Every representation fixes the "
                    + "contribution from the directions of nonzero height."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var m = F.Id("m");
        var n = F.Id("n");
        var p = F.Id("p");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var lattice = new Formula.Power(Seq(Mathbb, Grp(F.Id("Z"))), m);
        var witness = new Formula.Logic(
            Call("RealRep", m, n, p), FormulaLogicOperator.And,
            new Formula.Not(Call("IntegerRep", m, n, p)));
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("p"), lattice, witness);
        var even = Call("Even", n);
        var positive = new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, n);
        var dimension = new Formula.Relation(D(7), FormulaRelationOperator.LessThanOrEqual, m);
        return All("m", naturals, Imp(dimension,
            All("n", naturals, Imp(positive, Imp(even, exists)))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Imp(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
