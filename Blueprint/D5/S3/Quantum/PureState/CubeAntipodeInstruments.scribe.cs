using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeInstrumentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeInstruments.";

    private static Formula Both(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula FourStatement() => Both(
        Equal(new Formula.Binary(Call("Effect", F.Id("S")), FormulaBinaryOperator.Add,
            Call("Effect", F.Id("F"))), Num(1)),
        Equal(Call("S", F.Id("rho")), new Formula.Fraction(Seq(Num(2), Sp, F.Id("tau")), Num(3))));

    private static Formula FiveStatement() => Seq(Exists, Sp, F.Id("Phi"), Comma, Sp,
        Both(
            Equal(Call("Phi", F.Id("X")), Call("KrausSum", F.Id("X"))),
            Equal(new Formula.Binary(Call("Phi", F.Id("rho")), FormulaBinaryOperator.Multiply,
                F.Id("psi")), Num(0))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact qubit instruments for reversing the eight cube rays from four or five copies.",
        H("Preparing the orthogonal state on the cube"),
        Blocks(
            Paragraph(Text("Suppose an unknown pure qubit is promised to be one of the eight cube "
                + "vertices on the Bloch sphere. In stereographic coordinates its spinor is proportional "
                + "to (1,z). Write u for the squared modulus of z. The two allowed values are "
                + "2 plus or minus the square root of 3, and the four azimuths on each latitude "
                + "satisfy z to the fourth power equal to u squared. The spinor (-conjugate(z),1) "
                + "spans the orthogonal line. An N-fold tensor of identical spinors lies in the "
                + "symmetric space of dimension N+1. Its unnormalized Dicke coordinate of weight "
                + "j is z to the power j multiplied by the square root of the binomial coefficient "
                + "choosing j out of N.")),
            Describe.Lean(
                DescribeId.Create("cube-four-copy-instrument"),
                DeclarationHandle.Create(Module + "four_copy_instrument"),
                H("A heralded four-copy instrument"),
                StatementSource.FromAuthor(Disp(FourStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every promised z and u the two success Kraus operators "
                        + "map its normalized four-copy density matrix rho to two thirds of tau, "
                        + "the normalized projector onto the orthogonal qubit. The success and "
                        + "failure operator effects, the sums of the individual adjoint products, add to the identity on the five-dimensional "
                        + "input space. The success probability is therefore exactly two thirds.")),
                    Paragraph(Text("The two polynomial output pairs are one half of "
                        + "A=(1+z⁴,−4z) and B=(−4z³,1+z⁴). On a promised input their scalar "
                        + "multipliers of the orthogonal spinor are −2z and 2u. Before normalization "
                        + "the output coefficient is 4u+4u². Dividing by the fourth power of 1+u "
                        + "gives two thirds divided by 1+u, since (1+u)²=6u. The remaining "
                        + "three outcomes account exactly for the complementary effect. An upper "
                        + "bound for arbitrary successful instruments requires the independent "
                        + "classification of their allowed polynomial pairs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cube-five-copy-channel"),
                DeclarationHandle.Create(Module + "five_copy_channel"),
                H("A deterministic five-copy channel"),
                StatementSource.FromAuthor(Disp(FiveStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A single completely positive trace-preserving channel from "
                        + "the six-dimensional symmetric five-copy input space to a qubit agrees "
                        + "with the specified Kraus sum on every input matrix X. For any promised "
                        + "z and any overall spinor scaling, the output on its density matrix rho annihilates the spinor psi=(1,z). With "
                        + "a normalized input, positivity and trace one therefore give the unique "
                        + "projector onto the orthogonal qubit. On the full five-qubit space, an "
                        + "instrument can first project onto the symmetric subspace and reset its "
                        + "orthogonal complement to a fixed qubit. Promised products always enter "
                        + "the symmetric branch.")),
                    Paragraph(Text("Take the seven polynomial rows 2(A+zB), A+zB, A−zB, 3B, "
                        + "B, 3zA and zA. Divide every row by 4. Each row already points along "
                        + "the orthogonal ray on the promise. The unscaled integer coefficient "
                        + "Gram is diagonal with entries 16 times the binomial coefficients "
                        + "1,5,10,10,5,1. After dividing column j by the square root of its "
                        + "binomial coefficient, the effect is the identity. The finite Kraus "
                        + "channel theorem supplies the physical channel and its matrix action."))),
                DescribeRole.Theorem))));
}
