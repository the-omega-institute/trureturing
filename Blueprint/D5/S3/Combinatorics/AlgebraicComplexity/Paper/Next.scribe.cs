using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Paper;

internal sealed class NextDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paper, section \"One scale is all scales\": from one scale to the next", H("The paper, section \"One scale is all scales\": from one scale to the next"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Paper/Next.prop_next"),
                H("prop_next"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("**Paper: Proposition prop:next.** \"Let v be large, α ≥ 5 an integer and (lg v)^(Cα) ≤ v for a suitable constant C, which depends on the fixed power below. A program with the two properties of an accelerator at scale v, with Q ≤ v^(h₀α), program size at most v^(h₀α) and with B and the height of its trie at most a fixed power of α lg v gives a program with the two properties of an accelerator at scale v′ = v^α (without the bounds on height and exponents of Definition def:acc), with the same constants, exponent bound B + O(α² lg v) and program size at most v′^(4h₀). Its accepting runs take at most v′^(H−17) steps.\" The two properties are the fields of IsAccT, k is the fixed power, and H = 16h.")))))));
}
