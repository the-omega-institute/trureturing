using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class ContactRadiusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/ContactRadius";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectral estimates for the contact matrix and its all-orders convergence to three.",
        H("Uniform spectral bounds and their limit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-radius"),
                DeclarationHandle.Create(Module + ".realRadius"),
                H("Radius of a real matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Extend the real coefficients to the complex numbers, take the spectral radius and its real value."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("contact-radius"),
                DeclarationHandle.Create(Module + ".contactRadius"),
                H("Radius of the contact matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Cast the folded forward contact counts to the reals and apply realRadius."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("contact-radius-lower"),
                DeclarationHandle.Create(Module + ".contactRadius_lower"),
                H("Uniform lower spectral estimate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every positive k and positive length n with 3^n ≤ M, the contact radius is at least 3·(2/3)^(1/n).")),
                    Paragraph(Text("Normalize the reverse transition by three. Every row sum at depth n is at least 2/3. The row lower-radius inequality and Gelfand’s formula give the same lower bound for the radius of that power. Matrix power and scalar radius identities and transposition give the stated bound on the unnormalized forward radius. The proof reuses the row lower-radius and Gelfand results. "), Ref("D5/S1/Digit/Infinite/ResetCodebookGrowth.row_lower_radius"), Text(" and "), Ref("D5/S1/Digit/Infinite/ResetCodebookOrder.gelfand"), Text("."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("surviving-card-le"),
                DeclarationHandle.Create(Module + ".surviving_card_le"),
                H("A finite absorbing word"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any k, length n and integer s with 1-3^n ≤ 2s ≤ 3^n-1, at most 3^n-1 input words survive. Balanced ternary expansion of s supplies one absorbing input word with digits only zero and minus one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contact-radius-lt-three-all"),
                DeclarationHandle.Create(Module + ".contactRadius_lt_three_all"),
                H("Strict radius bound at each order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At any positive order take n so large that 3^n ≥ 2·floor(M/2)+1. The finite absorbing-word estimate bounds every normalized nth-power row sum by 1-3^(-n). The spectral radius of the normalized matrix is therefore below one. At order zero the empty core has radius zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("contact-radius-tendsto"),
                DeclarationHandle.Create(Module + ".contactRadius_tendsto"),
                H("Radius tends to three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For positive k, choose n = floor(log_3(3k+1)), which tends to infinity. The lower bound tends to three and the row bound gives a radius at most three. The squeeze proves convergence along all natural orders."))),
                DescribeRole.Theorem))));
}
