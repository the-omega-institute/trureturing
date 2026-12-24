using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class AngularFourthMomentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularFourthMoment.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026angularprimejump");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourth angular moments and prime-power jumps",
        H("Fourth angular moments and prime-power jumps"),
        Blocks(
            Paragraph(Text("The frozen theorem D5/S3/Zeros/GRH.riemannHypothesis puts the nontrivial zero "
                + "occurrences on the critical line. The width-one cosine identity uses this placement "
                + "for the actual zero sum. At delay zero that identity makes the total weight equal "
                + "to the real logarithmic derivative of completed zeta at three halves, which normalizes "
                + "the signed clock law. "), Ref("D5/S3/Zeros/GRH")),
            Result("angular-actual-fourth-moments", "actual_fourth_moments", "The shared ray and independent marginals have different fourth moments",
                "The same depth-four phase lookup is used in both preparations. The angular draw and the full signed width-one zero clock are independent. The held ray gives zero and the product of the marginals gives the exact complex coefficient times the clock visibility at four times the delay."),
            Result("angular-actual-prime-power-jump", "actual_prime_power_jump", "The fourth moment has an explicit prime-power jump",
                "At log(n)/4 for a prime power n, the product-marginal moment has two one-sided complex derivatives. The right derivative minus the left is four times the exact angular coefficient times the von Mangoldt weight, divided by the square root of n and the real logarithmic derivative of completed zeta at three halves. The held moment has derivative zero at the same point."))));

    private static DocumentBlock Result(string id, string declaration, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Theorem);
}
