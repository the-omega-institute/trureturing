using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class RationalRelativeSpinShellDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rotation can have a rational quaternion representative even when its positive unit normalization has irrational coordinates. To compare two lifts, retain their signs, multiply one by the conjugate of the reference and normalize this product. Write N for the squared quaternion norm. The measured table U has four real entries per family member, the coordinates of qᵢ times the conjugate of b divided by the positive square root of N(qᵢ)N(b). For each nonzero rational reference b and finite family q of nonzero rational Hamilton quaternions, RationalTable(U) means all entries are rational. OneNonzeroPerRow(U) means that in every row at least one measured coordinate is a nonzero rational number. Its position can vary between rows. PositiveCommonShell(t,q,b) means each tᵢ is positive rational and N(tᵢqᵢ)=N(b) for every member. The family may be empty.",
        H("A common rational shell for relative spins"),
        Blocks(Describe.Lean(DescribeId.Create("relative-family-shell"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalRelativeSpinShell.family_shell_iff"),
            H("Rationality of the complete normalized relative-spin table"),
            StatementSource.FromAuthor(Disp(Seq(F.Id("RationalTable"),Open,F.Id("U"),Close,Sp,Iff,Sp,F.Id("OneNonzeroPerRow"),Open,F.Id("U"),Close,Sp,Iff,Sp,Exists,Sp,F.Id("t"),Comma,Sp,F.Id("PositiveCommonShell"),Open,F.Id("t"),Comma,F.Id("q"),Comma,F.Id("b"),Close))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("For one row set A=N(qᵢ), B=N(b) and D=√(AB). The unnormalized product is nonzero, so choose a nonzero rational coordinate c. If the full row is rational, this coordinate supplies a nonzero rational entry. Conversely start with any observed nonzero rational entry r, and let c be its matching rational numerator. Then D=c/r is rational. The positive scale D/A brings qᵢ onto the reference shell. Conversely, any positive rational t with t²A=B gives D=tA. All four normalized coordinates are then rational. The scale is uniquely D/A because it is positive. A zero coordinate cannot determine D: with b=1 and q=i+j the real coordinate vanishes and each nonzero entry is 1/√2. The same argument applies independently to each row and supplies simultaneous scales.")),
                Paragraph(Text("On the rational shell with squared norm 575761, choose q=745+144i and b=756+65i. Their individual normalizations require √575761, while the relative spin is (180+19i)/181. The case b=q=1+i also distinguishes the instruments: its relative spin is 1 and its absolute real coordinate equals 1/√2. The route construction motivating the first example is recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7322491856."))),
            DescribeRole.Theorem))));
}
