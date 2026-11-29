using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using D = StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Algebra;

internal sealed class DendriformClassificationRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Algebra/DendriformClassificationRefutation.";
    private static readonly LibraryNoteRef Journal =
        LibraryNoteRef.Create("D5/L/Certificates/rakhimovbekbaev2025dendriform");
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/Certificates/rikhsiboev2026dendriformsurvey");

    private static readonly Formula FieldCarrier = F.Id("F");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two printed small-characteristic dendriform lists fail correctness.",
        H("Rikhsiboev Problem 7.3 and the published dendriform lists"),
        Blocks(
            Describe.Lean(DescribeId.Create("classification-claim"),
                DeclarationHandle.Create(Prefix + "claim"), H("Completeness and validity obligations"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Journal),
                Blocks(
                    Paragraph(Txt(
                        "Let V be the coordinate plane F × F of a field F. A pair (P, Q) "
                        + "consists of two F-bilinear maps from V × V to V. For c = 2 or 3, "
                        + "each allowed label of the corresponding theorem gives two matrices "
                        + "A and B, in that order. For x = (a,b) and y = (d,e), "
                        + "the products P(x,y) and Q(x,y) multiply A and B, respectively, "
                        + "by the column (ad, ae, bd, be).")),
                    Paragraph(Txt(
                        "Dend (P, Q) requires, for all x, y, z in V, the three identities "
                        + "P(P(x,y),z) = P(x,P(y,z)) + P(x,Q(y,z)), "
                        + "P(Q(x,y),z) = Q(x,P(y,z)), and "
                        + "Q(P(x,y),z) + Q(Q(x,y),z) = Q(x,Q(y,z)). "
                        + "An isomorphism to (P′, Q′) is an invertible F-linear map f with "
                        + "f(P(x,y)) = P′(f(x),f(y)) and f(Q(x,y)) = Q′(f(x),f(y)) for all x, y.")),
                    Paragraph(Txt(
                        "Completeness says that every pair of nonzero F-bilinear maps "
                        + "(P, Q) satisfying Dend is isomorphic to an allowed entry of "
                        + "Theorem 3.3 on pp. 916–917. Validity says that the products "
                        + "of every allowed entry of Theorem 3.4 on pp. 917–918 satisfy Dend. "
                        + "The two assertions come from completeness and validity, respectively, "
                        + "of the printed classifications.")),
                    Paragraph(Txt(
                        "Each table has labels 1–15 in journal order. For characteristic 2, "
                        + "the allowed parameters are δ₁ ≠ 0 at label 1, γ₄ ≠ 0 at label 2, "
                        + "and δ₄ ∈ {0,1} at label 10. For characteristic 3, they are "
                        + "δ₁ ≠ 0 at label 1 and δ₄ ∈ {0,1} at label 5. All parameters are "
                        + "elements of F and the other labels have no parameters."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("classification-refutation"),
                DeclarationHandle.Create(Prefix + "result"), H("The two obligations both fail"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Par(ClaimFormula())))),
                AssessedProvenance.FromRepo(Survey),
                Blocks(
                    Paragraph(Txt(
                        "In every field of characteristic 2 take "
                        + "P((a,b),(d,e)) = (ad, ad − ae + be) and "
                        + "Q((a,b),(d,e)) = (0, −ad + ae). Expansion gives all three identities. "
                        + "P(e₂,e₂) and Q(e₁,e₂) both equal e₂. If P((a,b),(a,b)) = 0, "
                        + "its first coordinate forces a = 0, and then the second forces b = 0. "
                        + "Here e₁ = (1,0) and e₂ = (0,1).")),
                    Paragraph(Txt(
                        "The left-product matrix of label 2 has zero first column. "
                        + "Each other left-product matrix has zero fourth column. The corresponding "
                        + "basis vector has left square zero, and its nonzero inverse image under "
                        + "any isomorphism would have left square zero in the model. "
                        + "Thus the table is incomplete over every field of characteristic 2.")),
                    Paragraph(Txt(
                        "In every field of characteristic 3 take label 5 at δ₄ = 1. "
                        + "Its A has rows (0,0,0,0), (0,2,1,0) and its B has rows "
                        + "(1,0,0,0), (0,1,0,1). At (e₁,e₂,e₂), the first identity "
                        + "has sides 0 and 2e₂. Thus the table contains an invalid entry over every field of "
                        + "characteristic 3. The public certificate uses Type 0. Both private proofs "
                        + "work in any carrier universe. Corrected exhaustive classifications, including "
                        + "isomorphism and parameter identifications, remain open."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("rikhsiboev-2026-problem-7-3-dendriform-classification"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula() =>
        Seq(Par(PositiveObligation(2, "complete")), Sp, Lor, Sp,
            Par(PositiveObligation(3, "valid")));

    private static Formula PositiveObligation(int characteristic, string property) =>
        Seq(Exists, Sp, Par(Seq(FieldCarrier, Colon, Sp, Name("Type"), Sp, Num(0))), Sp,
            OpenBracket, Call("Field", FieldCarrier), CloseBracket, Comma, Sp,
            Call("CharP", FieldCarrier, Num(characteristic)), Sp, Land, Sp,
            F.Text, Grp(F.Id("the"), Esc, F.Id("table"), Esc, F.Id("over"), Esc, FieldCarrier,
                Esc, F.Id("is"), Esc, F.Id(property)));

    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula Name(string value) => Seq(Operatorname, Grp(F.Id(value)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Inline Txt(string value) => D.Text(value);
}
