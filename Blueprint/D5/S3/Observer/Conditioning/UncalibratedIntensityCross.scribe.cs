using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class UncalibratedIntensityCrossDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many addresses suffice to detect an intensity disagreement under two unknown installations?",
        H("A sharp four-address certificate"),
        Blocks(
            Paragraph(Text("At each selected address h, two catalogues assign phases φ and ψ in turns. One installation t is common to every address of the first catalogue; the other installation u is common to every address of the second. The observations are sin²(π(t+φ)) and sin²(π(u+ψ)). A finite address set M is feasible if some t,u make all those observations coincide. Put D={φ−ψ} and S={φ+ψ}, where braces denote the fractional part.")),
            Describe.Lean(DescribeId.Create("uncalibrated-intensity-cross"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/UncalibratedIntensityCross.four_address_intensity_criterion"),
                H("A residue row and column characterize agreement"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("M"), Comma, Sp, Open, F.Id("P"), Open, F.Id("M"), Close, Sp, Iff, Sp,
                    F.Id("C"), Open, F.Id("M"), Close, Close, Sp, Land, Sp, Open, F.Id("P"), Open, F.Id("M"),
                    Close, Sp, Iff, Sp, F.Id("T"), Open, F.Id("M"), Close, Close, Sp, Land, Sp, F.Id("E")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("P(M) denotes feasibility and C(M) asserts that some a,b cover each selected address by D=a or S=b. T(M) requires feasibility separately for every subset of M of size at most four. E records four explicit addresses that fail together and succeed after any one is removed. The installations for different tested subsets may differ.")),
                    Paragraph(Text("The difference of squared sines at angles α and β is sin(α−β)sin(α+β). It vanishes exactly when the two angles differ by an integer multiple of π or their sum is such a multiple. Hence D={u−t} or S={−u−t} at each address. Conversely choose t=−(a+b)/2 and u=(a−b)/2. Each covered address then gives equal intensities.")),
                    Paragraph(Text("If every pair shares a coordinate, the row and column through any point cover the family; the empty family is feasible too. If two points differ in both coordinates, there are just two candidate crosses: one takes the row of the first point and column of the second, and the other reverses these choices. If both crosses fail, one counterpoint for each supplies a witness of size at most four.")),
                    Paragraph(Text("For the sharp example use the four residue corners (0,0),(0,1/2),(1/2,0),(1/2,1/2). Set φ=(S+D)/2 and ψ=(S−D)/2 to realize them by actual phases. Dropping any one corner allows the opposite row and column to cover the other three. All four together resist every cross."))),
                DescribeRole.Theorem))));
}
