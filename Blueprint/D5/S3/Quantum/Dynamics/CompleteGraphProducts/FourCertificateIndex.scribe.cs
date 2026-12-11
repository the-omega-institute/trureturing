using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class FourCertificateIndexDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact enumeration and typed coverage of the bounded four-factor domain.",
        H("Exact candidate index"),
        Blocks(
            Paragraph(Text("For each sorted initial pair the row enumerates the third shifted order up to 30. Solving the dominance inequality in the fourth shifted order restricts its range before the gcd and rational floor filters. The resulting list is compared to the indices of the typed witnesses.")),
            Describe.Lean(
                DescribeId.Create("mem-row-indices-iff"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateIndex.mem_rowIndices_iff"),
                H("Membership in the candidate index"),
                StatementSource.FromAuthor(F.Disp(F.Seq(F.Id("I"), F.Sp, F.Leftrightarrow, F.Sp, F.Id("A")))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("I states that the final two indices are in the row for the initial pair. A states IsAdmissibleFour and that the gcd of all four shifted orders is one."))),
                DescribeRole.Theorem))));
}
