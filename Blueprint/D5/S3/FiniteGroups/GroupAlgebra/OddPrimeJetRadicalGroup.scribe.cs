using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra;

internal sealed class OddPrimeJetRadicalGroupDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GroupAlgebra/OddPrimeJetRadicalGroup.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Principal units in the actual original-label kernel.", H("Actual principal units"), Blocks(
            Paragraph(Text("Let p be any odd prime, K a field in an arbitrary universe over F=ZMod p, and q an F-linear map with q(1)=0. The kernel of the actual original-group label projection consists of invertible original commuting endomorphisms paired with the identity original additive-group label. The unit group of the actual commutant algebra is canonically isomorphic to this kernel: the forward map retains the invertible operator and adds the identity label; the inverse retains the operator and its inverse.")),
            Describe.Lean(DescribeId.Create("odd-prime-jet-actual-principal-commute"),
                DeclarationHandle.Create(Prefix + "actualPrincipalUnits_commute"), H("Commutativity in the original group"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The leading-one subgroup is abelian in the actual original group. This transports the commutativity of the principal units through the native kernel equivalence; all original intertwining equations are retained."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-prime-jet-actual-principal-pow"),
                DeclarationHandle.Create(Prefix + "actualPrincipalUnits_pow"), H("Prime exponent in the original group"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each actual leading-one kernel element has p-th power equal to the group identity, including the original-label component."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("odd-prime-jet-actual-principal-cardinality"),
                DeclarationHandle.Create(Prefix + "actualPrincipalUnits_cardinality"), H("The exact actual subgroup order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For finite K of order p^n, this actual subgroup has order p^(n(p−2)+n²). The count allows all prime-field-linear top endomorphisms and every normalized parameter q. These are consequences of the radical structure and its actual operator realization; no additional literature novelty is asserted."))), DescribeRole.Theorem)))));
}
