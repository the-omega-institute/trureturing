using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Entropy.CsirmazIngleton;

internal sealed class FiniteSupportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Entropy/CsirmazIngleton/FiniteSupport";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conditional product laws and the minimum recurrence supply the finite proof.",
        H("Entropy conditioning and Pascal summation"),
        Blocks(
            Paragraph(Text("On each conditioning block, the smaller of the two nonnegative remainder expressions obeys a two-child estimate. Summation with Pascal weights cancels the intermediate layers. A conditionally independent product supplies the entropy identities against which the estimate is evaluated.")),
            Describe.Lean(
                DescribeId.Create("profile"),
                DeclarationHandle.Create(Module + ".Profile"),
                H("Entropy coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The profile assigns one real value to every finite block of labels."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cmi"),
                DeclarationHandle.Create(Module + ".cmi"),
                H("Conditional mutual information in coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the entropy of the conditioning block and the entropy of the full union from the two conditional marginal terms."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("shannon"),
                DeclarationHandle.Create(Module + ".Shannon"),
                H("Shannon nonnegativity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every triple of blocks has nonnegative conditional mutual information. The blocks may intersect."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("defect"),
                DeclarationHandle.Create(Module + ".defect"),
                H("The two conditional defects"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The defect of Z adds the information between X and Z given Y and the information between Y and Z given X, both in the ambient conditioning block."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("remainder"),
                DeclarationHandle.Create(Module + ".remainder"),
                H("The complementary remainder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum adds the two CMI terms with enlarged contexts and the CMI of the auxiliary pair."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ingleton"),
                DeclarationHandle.Create(Module + ".ingleton"),
                H("The Ingleton expression"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The score is the complementary remainder minus the CMI of the primary pair."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("minimum"),
                DeclarationHandle.Create(Module + ".minimum"),
                H("The minimum remainder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The smaller of the primary CMI and the complementary remainder gives a nonnegative boundary value under the Shannon conditions."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cmi-comm"),
                DeclarationHandle.Create(Module + ".cmi_comm"),
                H("Symmetry of the conditional mutual information"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Interchanging the first two blocks preserves the four terms.")))),
            Describe.Lean(
                DescribeId.Create("cmi-chain"),
                DeclarationHandle.Create(Module + ".cmi_chain"),
                H("Conditional mutual information chain rule"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Split the union in the second block and adjoin its first part to the conditioning set for the second summand.")))),
            Describe.Lean(
                DescribeId.Create("defect-union-le"),
                DeclarationHandle.Create(Module + ".defect_union_le"),
                H("The defect of a conditionally independent union"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A vanishing CMI of the two blocks given the primary pair lets the chain rule bound the union defect by the sum.")))),
            Describe.Lean(
                DescribeId.Create("journal-four-of-conditioning-blocks"),
                DeclarationHandle.Create(Module + ".journal_four_of_conditioning_blocks"),
                H("The journal row from indexed conditioning blocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The root equality, child transports, four vanishing CMIs and prefix defect bound give the binomially weighted recurrence. The nonnegative boundary gives the journal inequality.")))),
            Describe.Lean(
                DescribeId.Create("finite-profile"),
                DeclarationHandle.Create(Module + ".finiteProfile"),
                H("Entropy of finite marginals"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Restrict the family of readouts to the indicated block, take its finite pushforward law and apply Shannon entropy."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("pushforward-comp"),
                DeclarationHandle.Create(Module + ".pushforward_comp"),
                H("Composition of finite pushforwards"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum over the fibers of the intermediate map and use fiberwise summation for the composite map.")))),
            Describe.Lean(
                DescribeId.Create("finite-profile-empty"),
                DeclarationHandle.Create(Module + ".finiteProfile_empty"),
                H("The empty marginal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The empty product has one point. Its mass is one, so its entropy is zero.")))),
            Describe.Lean(
                DescribeId.Create("finite-profile-shannon"),
                DeclarationHandle.Create(Module + ".finiteProfile_shannon"),
                H("Shannon nonnegativity of a finite law"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The block CMI agrees with the existing finite conditional mutual information and inherits its nonnegativity.")))),
            Describe.Lean(
                DescribeId.Create("product-law"),
                DeclarationHandle.Create(Module + ".productLaw"),
                H("A finite conditional product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiply the base mass by the product of the factor masses on that base fiber."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("product-law-is-law"),
                DeclarationHandle.Create(Module + ".productLaw_is_law"),
                H("Normalization of the conditional product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each factor sums to one on every positive-mass base fiber. Fibers of base mass zero contribute zero.")))),
            Describe.Lean(
                DescribeId.Create("pushforward-product-law-pair"),
                DeclarationHandle.Create(Module + ".pushforward_productLaw_pair"),
                H("A factor marginal of the conditional product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Retain the base and a selected factor, and sum all other factors out.")))),
            Describe.Lean(
                DescribeId.Create("pushforward-congr-of-preserving"),
                DeclarationHandle.Create(Module + ".pushforward_congr_of_preserving"),
                H("Transport by a mass-preserving permutation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A sample permutation that preserves masses transports a readout without changing its pushforward law.")))),
            Describe.Lean(
                DescribeId.Create("entropy-pushforward-injective"),
                DeclarationHandle.Create(Module + ".entropy_pushforward_injective"),
                H("Entropy under injective relabeling"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The image law is the original readout law extended by zero along the injection, preserving entropy.")))),
            Describe.Lean(
                DescribeId.Create("finite-profile-image"),
                DeclarationHandle.Create(Module + ".finiteProfile_image"),
                H("Entropy transport on blocks of labels"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Reindexing retained coordinates along an injection gives the same entropy as selecting their image block.")))),
            Describe.Lean(
                DescribeId.Create("read-pair"),
                DeclarationHandle.Create(Module + ".readPair"),
                H("Projection of a factor pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Boolean selector chooses the first or second component."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("product-readout"),
                DeclarationHandle.Create(Module + ".productReadout"),
                H("Coordinates of a conditional product"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A coordinate with no factor owner reads the base. A coordinate with a factor owner reads that pair."))), DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cmi-product-readout-eq-zero"),
                DeclarationHandle.Create(Module + ".cmi_productReadout_eq_zero"),
                H("Independence of disjoint factor readouts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two blocks use disjoint nonbase factors. Their joint conditional law factorizes over the base readout.")))))));
}
