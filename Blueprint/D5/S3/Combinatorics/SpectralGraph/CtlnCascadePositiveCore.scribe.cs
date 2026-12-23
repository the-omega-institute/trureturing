using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnCascadePositiveCoreDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/CtlnCascadePositiveCore.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var k = F.Id("k");
        var ell = Ell;
        var top = Subtract(k, D(1));
        var next = Add(ell, D(1));
        var r = F.Id("R");
        var m = F.Id("M");
        var bottomScale = Sub(F.Id("W"), D(0));
        var levelScale = F.Id("U");
        var x = F.Id("x");
        var v = F.Id("v");
        var ones = Seq(Mathbf, Grp(D(1)));
        var coreMatrix = Add(F.Id("I"), Multiply(k, Multiply(F.Id("N"), Sub(F.Id("D"), F.Id("w")))));
        var a = F.Id("a");
        var b = F.Id("b");
        var d = F.Id("d");
        var e = F.Id("e");
        var alpha = Sub(Alpha, ell);
        var baseCoefficient = Add(D(1), Multiply(Pow(k, D(2)), m));
        var bottomCoefficient = Multiply(Pow(k, D(5)), Multiply(bottomScale, Pow(m, D(2))));
        var topNumerator = Subtract(Add(Subtract(Pow(k, D(2)), k), D(1)), x);
        var topValue = Subtract(new Formula.Fraction(topNumerator, Multiply(Pow(k, D(3)), Sub(levelScale, top))),
            Multiply(Sub(Alpha, top), x));
        var stepValue = Subtract(new Formula.Fraction(Add(top, Sub(a, next)), Multiply(Pow(k, D(2)), Sub(levelScale, ell))),
            Multiply(alpha, x));

        return DocumentDefinition.Create(ScribeNode.Create(
            "A strictly positive real solve for the weighted CTLN cascade at the fixed coefficient k.",
            H("Strict positivity on the cascade core"),
            Blocks(
                Paragraph(Text("Use the core of Section 3 with a hub at vertex 0, five base vertices, and one triple per level from 2 through "),
                    Math(top), Text(". The source-column weights form the diagonal "),
                    Math(Sub(F.Id("D"), F.Id("w"))), Text(" and N is the core non-edge matrix. The choice of scales is "),
                    Math(Seq(Equal(r, D(1, 0, 2, 4)), Comma, Sp, Equal(m, Pow(r, Subtract(k, D(2)))))),
                    Text(". The bottom weight is R times the least common multiple of the integers from 1 through "),
                    Math(top), Text(", and "), Math(Equal(Sub(levelScale, ell),
                        Multiply(Multiply(m, bottomScale), Pow(r, Subtract(ell, D(1)))))),
                    Text(" uses the amplified bottom scale at level 1.")),
                Describe.Lean(DescribeId.Create("ctln-cascade-positive-core"),
                    DeclarationHandle.Create(Owner + "exists_positive_core_solution"), H("Positive forced core solve"),
                    StatementSource.FromAuthor(Disp(Seq(Exists, Sp, v, Sp, Gt, Sp, D(0), Comma, Sp,
                        Equal(Multiply(coreMatrix, v), ones)))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("For every natural "), Math(Seq(k, Sp, Geq, Sp, D(3))),
                            Text(", the solution has strictly positive real entries and the matrix equation uses their componentwise embedding into the complex numbers. This specializes the row elimination of Proposition 3.2 to "),
                            Math(Seq(Equal(F.Id("c"), k), Comma, Sp, Equal(F.Id("q"), top))),
                            Text(" with the fixed amplifier above.")),
                        Paragraph(Text("Write "), Math(Equal(x, Sub(v, D(1)))),
                            Text(". The base rows give the hub and vertex-2 coordinates "),
                            Math(Seq(Equal(Sub(v, D(0)), new Formula.Fraction(Add(top, x), Pow(k, D(2)))), Comma, Sp,
                                Equal(Sub(v, D(2)), new Formula.Fraction(Subtract(D(1), x), k)), Comma, Sp,
                                Equal(Sub(v, D(2)), Subtract(D(1), Multiply(k, Sub(v, D(0))))))),
                            Text(". Every tower P coordinate equals x. With "),
                            Math(Equal(alpha, new Formula.Fraction(Subtract(k, ell), ell))),
                            Text(", use the hub equation to obtain the top A coordinate and the B rows to descend through the tower. Writing the A and B coordinates as a and b gives")),
                        new DocumentBlock.DisplayFormula(new Formula.Aligned([
                            Equal(Sub(a, top), topValue),
                            Seq(Equal(Sub(a, ell), stepValue), Comma, Quad, Sp, D(2), Sp, Leq, Sp, ell, Sp, Lt, Sp, top),
                            Equal(Sub(b, ell), new Formula.Fraction(Subtract(D(1), Sub(a, ell)), k)),
                            Equal(Sub(a, D(2)), Subtract(Multiply(bottomCoefficient, x), top))
                        ])),
                        Paragraph(Text("The last equality is the bottom B row after substituting the two base coordinates feeding it. The backward equations express "),
                            Math(Equal(Sub(a, ell), Subtract(Sub(d, ell), Multiply(Sub(e, ell), x)))),
                            Text(". Matching the two expressions for the level-2 A coordinate fixes "),
                            Math(Equal(x, new Formula.Fraction(Add(top, Sub(d, D(2))), Add(bottomCoefficient, Sub(e, D(2)))))),
                            Text(". At k equal to three the top is level 2 and the descent has no intermediate step.")),
                        Paragraph(Text("The bounds give "), Math(Seq(D(0), Sp, Lt, Sp, x, Sp, Lt, Sp,
                            new Formula.Fraction(D(1), Multiply(Pow(k, D(4)), Multiply(bottomScale, Pow(m, D(2))))))),
                            Text(" and "), Math(Seq(Multiply(baseCoefficient, x), Sp, Lt, Sp, D(1))),
                            Text(", which makes the base coordinates strictly positive. For every tower level the backward solution satisfies "),
                            Math(Seq(D(0), Sp, Lt, Sp, Sub(a, ell), Sp, Lt, Sp, D(1))),
                            Text(", so both A and B coordinates are strictly positive."))),
                    DescribeRole.Theorem))));
    }

    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
}
