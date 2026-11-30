using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AlgebraicComplexity.Nc.Cross;

internal sealed class NearDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "States, and the terms of the expansion of `det [[X, AΛB],[B'ΛA', Y]]`", H("States, and the terms of the expansion of `det [[X, AΛB],[B'ΛA', Y]]`"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create("D5/S3/Combinatorics/AlgebraicComplexity/Nc/Cross/Near.card_rgrp"),
                H("card_rgrp"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Combinatorics/anthropic2026vp")),
                Blocks(Paragraph(Text("The definitions for the step \"The coefficients\" of the proof of Proposition prop:identity; the step itself is in Paper/Identity.lean (Paper.prop_identity_schur to Paper.prop_identity_near). In the paper's letters `X = M₁`, `Y = M₂`, `A = F`, `A' = F′`, `B = G`, `B' = −G′` and `Λ = D`.")))))));
}
