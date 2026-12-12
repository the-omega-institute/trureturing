using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Instruments;

internal sealed class JointEffectCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two calibration inputs with positive sector floors bound the error of one fixed detector effect.",
        H("Joint calibration of a fixed detector effect"),
        Blocks(Describe.Lean(
            DescribeId.Create("squared-error-from-joint-calibration"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Measurement/Instruments/JointEffectCalibration.sq_sub_le_of_joint_calibration"),
            H("Squared detector error from two wrong-outcome weights"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On a finite complex matrix space, let E be one fixed effect with 0 ≤ E ≤ I, " +
                    "let P be an orthogonal projection, and put Q = I − P. Matrix inequalities " +
                    "use Loewner order. The unnormalized calibration matrices X₊ and X₋ must satisfy " +
                    "λ₊P ≤ X₊ and λ₋Q ≤ X₋ with positive real floors λ₊ and λ₋. These inequalities " +
                    "imply positivity of both inputs and give coverage of the entire respective sectors. " +
                    "The inputs may have different traces and may include weight outside those sectors.")),
                Paragraph(Text(
                    "Write e₊ = Re Tr((I − E)X₊) for the miss weight and e₋ = Re Tr(EX₋) for the " +
                    "false-click weight. Both traces use the identical effect E, with I − E giving " +
                    "its complementary outcome. These are absolute weights on the unnormalized " +
                    "inputs. When a positive upstream selection factor multiplies one input, it " +
                    "multiplies that input’s wrong weight and its certified floor by the same factor.")),
                Paragraph(Text(
                    "Trace positivity against each floor bounds the trace of the corresponding " +
                    "wrong-outcome compression. A positive compression is bounded by its trace " +
                    "times the sector projection, and an effect is also bounded by the identity. " +
                    "The sum of the two compressions minus (E − P)² is the positive semidefinite E − E². " +
                    "If both wrong weights vanish, the Hermitian difference E − P has square zero " +
                    "and therefore vanishes.")),
                Paragraph(Text(
                    "For a folded Bell application, fix the Bell record and pair-detector setting. " +
                    "A regional application requires an identification of the full admitted detector " +
                    "input space, evidence that its pulled-back effect is identical for both " +
                    "calibration preparations and the production readout, and joint preparation " +
                    "support certifying both floors after selection."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var E = F.Id("E");
        var P = F.Id("P");
        var identity = F.Id("I");
        var ePlus = new Formula.Subscript(F.Id("e"), Plus);
        var eMinus = new Formula.Subscript(F.Id("e"), Minus);
        var lambdaPlus = new Formula.Subscript(LambdaLower, Plus);
        var lambdaMinus = new Formula.Subscript(LambdaLower, Minus);
        var squaredError = new Formula.Power(Seq(Open, E, Minus, P, Close), D(2));
        var worstRatio = Seq(
            Operatorname, Grp(F.Id("max")), Open,
            Frac, Grp(ePlus), Grp(lambdaPlus), Comma, Sp, Frac, Grp(eMinus), Grp(lambdaMinus), Close);
        var cap = Seq(Operatorname, Grp(F.Id("min")), Open, D(1), Comma, Sp, worstRatio, Close);
        var zeroWeights = Seq(Open, ePlus, Eq, D(0), Sp, Land, Sp, eMinus, Eq, D(0), Close);
        var exactError = Seq(Open, zeroWeights, Sp, Rightarrow, Sp, E, Eq, P, Close);

        return Disp(Seq(squaredError, Sp, Leq, Sp, cap, Sp, identity, Quad, Land, Quad, exactError));
    }
}
