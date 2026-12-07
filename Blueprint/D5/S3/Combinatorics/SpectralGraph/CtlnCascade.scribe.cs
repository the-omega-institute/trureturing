using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnCascadeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/CtlnCascade.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var k = F.Id("k");
        var j = F.Id("j");
        var t = F.Id("t");
        var x = F.Id("x");
        var indeterminate = F.Id("X");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var top = Subtract(k, D(1));
        var twiceK = Multiply(D(2), k);
        var core = Sub(F.Id("I"), k);
        var matrix = Sub(F.Id("T"), k);
        var even = Sub(F.Id("E"), k);
        var polynomial = Sub(F.Id("P"), k);
        var amplifier = F.Id("M");
        var levelWeight = F.Id("U");
        var suffixWeight = F.Id("A");
        var entry = App(x, D(1));
        var ones = Seq(Mathbf, Grp(D(1)));
        var shifted = Subtract(Multiply(t, F.Id("I")), matrix);
        var atLeastThree = Seq(D(3), Sp, Leq, Sp, k);
        var lowerJ = Subtract(k, j);
        var ell = Ell;
        var onePlusInverse = Add(D(1), Fraction(D(1), t));

        var suffix = Fold(Prod, Seq(ell, Sp, Lt, Sp, j, Sp, Leq, Sp, top),
            Fraction(Sub(levelWeight, j), Pow(t, D(2))));
        var forcedRight = Add(t, Multiply(Group(onePlusInverse),
            Fold(Sum, Seq(D(1), Sp, Leq, Sp, ell, Sp, Leq, Sp, top), Group(suffix))));
        var coefficient = Fraction(App(polynomial, t), Pow(t, Subtract(twiceK, D(2))));
        var charpoly = Equal(App(Op("charpoly"), matrix), Multiply(Pow(indeterminate, k), polynomial));
        var forced = Equal(Multiply(coefficient, entry), forcedRight);

        var weights = Equal(Sub(suffixWeight, j),
            Fold(Prod, Seq(lowerJ, Sp, Leq, Sp, ell, Sp, Leq, Sp, top),
                Sub(levelWeight, ell)));
        var evenTerm = Multiply(
            Multiply(Fraction(k, lowerJ), Sub(suffixWeight, j)),
            Pow(indeterminate, Subtract(twiceK, Multiply(D(2), j))));
        var evenSum = Fold(Sum, Seq(D(1), Sp, Leq, Sp, j, Sp, Leq, Sp, top), Group(evenTerm));
        var constant = Multiply(Multiply(k, amplifier), Sub(suffixWeight, top));
        var evenPolynomial = Equal(even, Add(Add(Pow(indeterminate, twiceK), evenSum), constant));
        var derivativePolynomial = Equal(polynomial,
            Add(even, Multiply(Fraction(D(1), twiceK), Seq(even, Apos))));
        var hubRow = Pow(Sub(F.Id("e"), D(0)), F.Id("T"));
        var effective = Equal(matrix,
            Subtract(Multiply(F.Id("N"), Sub(F.Id("D"), F.Id("w"))), Multiply(ones, hubRow)));
        var scale = Equal(Sub(levelWeight, ell),
            Multiply(Multiply(amplifier, Sub(F.Id("W"), D(0))), Pow(F.Id("R"), Subtract(ell, D(1)))));
        var forcing = Equal(Multiply(Group(shifted), x), ones);
        var allSolutions = All(x, new Formula.TypeArrow(core, complex), Imp(forcing, forced));
        var nonzeroParameters = All(t, complex, Imp(NotEqual(t, D(0)), allSolutions));

        return DocumentDefinition.Create(ScribeNode.Create(
            "Characteristic polynomial and forced coordinate of the weighted CTLN cascade.",
            H("The weighted CTLN cascade"),
            Blocks(
                Paragraph(Text("The weighted core uses the non-edge matrix of Liu's combinatorial threshold-linear network in Section 3, with scale ratio "),
                    Math(Equal(F.Id("R"), D(1, 0, 2, 4))), Text(" and amplifier "),
                    Math(Equal(amplifier, Pow(F.Id("R"), Subtract(k, D(2))))), Text(". Its index type "),
                    Math(core), Text(" is the disjoint union of the hub, the five base vertices, and one triple per level from two through "),
                    Math(top), Text(". The base order is 2, 1, 5, 3, 4 and each triple is ordered P, B, A.")),
                Paragraph(Math(effective),
                    Text(" is the effective matrix. Here N is the core non-edge matrix, the diagonal holds the column weights, and the hub weight is one.")),
                Paragraph(Text("The scale "), Math(scale),
                    Text(" uses the paper's bottom weight "), Math(Sub(F.Id("W"), D(0))),
                    Text(", which is the scale ratio times the least common multiple from one through "), Math(top), Text(".")),
                new DocumentBlock.DisplayFormula(new Formula.Aligned([weights, evenPolynomial, derivativePolynomial])),
                Describe.Lean(DescribeId.Create("cascade-charpoly"),
                    DeclarationHandle.Create(Owner + "cascade_charpoly"), H("Characteristic polynomial"),
                    StatementSource.FromAuthor(Disp(All(k, naturals, Imp(atLeastThree, charpoly)))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("This is the polynomial identity of Proposition 3.1, equation (5), for the indicated weights. The polynomial variable is over the complex numbers. The non-hub block of the shifted matrix is lower triangular with diagonal t. Normalizing the hub coordinate to one and eliminating the other rows gives the scalar Schur complement at nonzero t, "),
                        Math(Fraction(App(polynomial, t), Pow(t, Subtract(twiceK, D(1))))),
                        Text(". The determinant identity at nonzero t extends to a polynomial identity by agreement on infinitely many points."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("cascade-resolvent-coordinate"),
                    DeclarationHandle.Create(Owner + "cascade_resolvent_coordinate"), H("Forced coordinate at vertex 1"),
                    StatementSource.FromAuthor(Disp(All(k, naturals, Imp(atLeastThree, nonzeroParameters)))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("Read the non-hub rows with constant forcing one, subtract the same affine offset at every level, and unroll the resulting recurrence. The hub row fixes the top endpoint. The characteristic polynomial identifies the coefficient of the vertex-1 coordinate. An empty suffix product is one. The equation holds for every solution under the stated hypotheses.")),
                        Paragraph(Text("The quantitative padding argument uses this equation with the inverse of the shifted matrix applied to the all-ones vector in the region where that inverse exists. The numerator and polynomial lower bound contain the same product of level scales. Its cancellation bounds the vertex-1 coordinate before substitution through the other rows."))),
                    DescribeRole.Theorem)),
            anchors: [Source.Anchor]));
    }

    private static Formula Sub(Formula symbol, Formula index) => new Formula.Subscript(symbol, index);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Fraction(Formula numerator, Formula denominator) => new Formula.Fraction(numerator, denominator);
    private static Formula App(Formula function, Formula argument) => new Formula.Apply(function, [argument]);
    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Group(Formula value) => Seq(Open, value, Close);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Colon, Sp, type, Comma, Sp, body);
    private static Formula Imp(Formula premise, Formula body) => Seq(premise, Sp, Longrightarrow, Sp, body);
    private static Formula Fold(Formula symbol, Formula bounds, Formula term) =>
        Seq(Sub(symbol, bounds), Sp, term);
}
