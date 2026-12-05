using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.LabelledQubit;

internal sealed class NativeWordCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite address experiment keeps all labelled words distinct. Its observed rows may agree even when its gate addresses differ.",
        H("Counting finite native words"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("wordrow-restrict"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.wordRow_restrict"),
                H("Restriction to a finite word"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reading a position in a truncated gate stream gives the row computed from the inverse product of exactly the gates through that position. Later gates do not affect it."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nativewordcount-eq-rowlaw"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.nativeWordCount_eq_rowLaw"),
                H("Counting measure on a row cylinder"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The number of length-n gate words that induce a specified row prefix, divided by the total of 64 to the power n, equals the conditional row-cylinder probability for any prescribed prior inverse frame."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("nativewordcount-eq-product"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/LabelledQubit/NativeWordCount.nativeWordCount_eq_product"),
                H("Multiplication of address counts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each stay, measured from the preceding row or the given initial row, contributes a factor of 32. Each change contributes a factor of 16. Their product counts all compatible labelled gate words including the empty word."))), DescribeRole.Theorem))));
}
